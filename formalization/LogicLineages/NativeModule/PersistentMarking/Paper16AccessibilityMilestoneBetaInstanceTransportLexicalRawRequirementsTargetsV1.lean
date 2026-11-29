module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalLessThan (constantOne)
open InternalApplicationCertificateConstructors (leftOf rightOf pairOf)
open InternalApplicationValidityStackAppend (append)
open InternalEqualityTest (equalityTest subtract predecessor)
open InternalRawListRecursion (lookup)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparseFieldParser (atRaw scratchRow)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowLexicalAlgorithm (requirements)
open NumberedWindowAnnotationAlgorithm (annotations declaration)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (requirementDischarge)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (AnnotationFit RawRequirementsFit)

def after {arity : Nat} (P : Program 1) (input : Program arity) : Program arity :=
  .composition P (fun _ : Fin 1 => input)

def requireFlag {arity : Nat} (test result : Program arity) : Program arity :=
  branch (normalize test) (constantZero arity) result

def needPredecessor {arity : Nat} (need : Program arity) : Program arity :=
  after predecessor need

def joinRequirements : Program 2 :=
  let first := Program.projection (0 : Fin 2)
  let last := Program.projection (1 : Fin 2)
  let payload : Program 2 := .composition append ![needPredecessor first,needPredecessor last]
  branch first (constantZero 2) (branch last (constantZero 2) (after .succ payload))

def dischargeRequirements : Program 2 :=
  let need := Program.projection (0 : Fin 2)
  let run : Program 2 := .composition requirementDischarge ![needPredecessor need,.projection 1]
  branch need (constantZero 2) run

/-- Each slot is the original native scratch singleton list. -/
def singletonRequirement : Program 2 :=
  let entry := pairOf (.projection 0) (.projection 1)
  let payload : Program 2 := .composition InternalListCodec.consCode ![entry,constantZero 2]
  after .succ payload

def earlierRequirements (key : Program 4) : Program 4 :=
  let distance : Program 4 := .composition subtract ![key,.projection 0]
  .composition lookup ![distance,.projection 1]

def termRequirements (key : Program 4) : Program 4 := leftOf (earlierRequirements key)
def argsRequirements (key : Program 4) : Program 4 := rightOf (earlierRequirements key)

def eqRequirements {arity : Nat} (left right : Program arity) : Program arity :=
  .composition equalityTest ![left,right]

def fieldAt (i : Nat) : Program 4 := atRaw (field i)

def ordinaryRequirements (AnnArgs DeclArgs : Program 1) : Program 4 :=
  let args := fieldAt 1
  let expected := after DeclArgs (fieldAt 0)
  requireFlag (eqRequirements (after AnnArgs args) expected) (argsRequirements args)

def numberedRequirements (AnnArgs DeclArgs : Program 1) : Program 4 :=
  let base := fieldAt 3
  let extra := fieldAt 4
  let expected := after DeclArgs (fieldAt 0)
  let joined : Program 4 := .composition joinRequirements ![argsRequirements base,argsRequirements extra]
  requireFlag (eqRequirements (after AnnArgs base) expected) joined

def auxiliaryRequirements (Ann : Program 1) : Program 4 :=
  let dom := fieldAt 0
  let cod := fieldAt 1
  let fn := fieldAt 2
  let arg := fieldAt 3
  let functionCheck := eqRequirements (after Ann fn) (consOf dom cod)
  let argumentCheck := eqRequirements (after Ann arg) dom
  .composition joinRequirements
    ![requireFlag functionCheck (termRequirements fn),requireFlag argumentCheck (termRequirements arg)]

def requirementTermRows (Ann AnnArgs DeclArgs : Program 1) : List (Nat × Nat × Program 4) :=
  [(0,2,constantOne 4),
   (1,2,.composition singletonRequirement ![fieldAt 1,fieldAt 0]),
   (2,2,.composition dischargeRequirements ![termRequirements (fieldAt 1),fieldAt 0]),
   (3,1,constantOne 4),
   (4,2,ordinaryRequirements AnnArgs DeclArgs),
   (5,5,numberedRequirements AnnArgs DeclArgs),
   (6,4,auxiliaryRequirements Ann)]

def requirementRoute (fallback : Program 1) : List (Nat × Nat × Program 4) → Program 4
  | [] => atRaw fallback
  | (tag,arity,row) :: rest =>
    branch (normalize (atRaw (header tag arity))) (requirementRoute fallback rest) row

def requirementArgsRow : Program 4 :=
  let cell : Program 4 := .composition joinRequirements
    ![termRequirements (atRaw cellHead),argsRequirements (atRaw cellTail)]
  branch (atRaw cellGood) (constantZero 4) cell

def requirementBase : Program 2 := pairOf (constantZero 2) (constantOne 2)

def requirementTableStep (fallback Ann AnnArgs DeclArgs : Program 1) : Program 4 :=
  pairOf (requirementRoute fallback (requirementTermRows Ann AnnArgs DeclArgs)) requirementArgsRow

def requirementTableRow (fallback Ann AnnArgs DeclArgs : Program 1) : Program 1 :=
  .composition (scratchRow requirementBase (requirementTableStep fallback Ann AnnArgs DeclArgs))
    ![.projection 0,constantZero 1,constantZero 1]

/-- The only fallback is the context-independent lexical value at an
off-layout raw term. Each well-formed original term and every raw
argument cell take the stated recursive row. -/
def selectedTermRequirements (fallback Ann AnnArgs DeclArgs : Program 1) : Program 1 :=
  leftOf (requirementTableRow fallback Ann AnnArgs DeclArgs)

def selectedArgsRequirements (fallback Ann AnnArgs DeclArgs : Program 1) : Program 1 :=
  rightOf (requirementTableRow fallback Ann AnnArgs DeclArgs)

def ArgumentAnnotationFit (AnnArgs : Program 1) : Prop :=
  ∀ raw, evaluate AnnArgs (raw ::ᵥ nil) = pack (annotations raw).2

def DeclarationArgumentFit (DeclArgs : Program 1) : Prop :=
  ∀ head, evaluate DeclArgs (head ::ᵥ nil) = pack (declaration head).2

def OffLayoutRequirementFit (fallback : Program 1) : Prop :=
  ∀ raw, (∀ tag arity, (tag,arity) ∈ NumberedWindowInternalCoverSelectedValidityTargets.layout →
    evaluate (header tag arity) (raw ::ᵥ nil) ≠ 1) →
    evaluate fallback (raw ::ᵥ nil) = positiveRequirementCode (requirements raw).1

def ArgsRequirementsFit (Req : Program 1) : Prop :=
  ∀ raw, evaluate Req (raw ::ᵥ nil) = positiveRequirementCode (requirements raw).2

def RawRequirementTableFit : Prop :=
  ∀ (fallback Ann AnnArgs DeclArgs : Program 1),
    OffLayoutRequirementFit fallback → AnnotationFit Ann →
    ArgumentAnnotationFit AnnArgs → DeclarationArgumentFit DeclArgs →
    RawRequirementsFit (selectedTermRequirements fallback Ann AnnArgs DeclArgs) ∧
    ArgsRequirementsFit (selectedArgsRequirements fallback Ann AnnArgs DeclArgs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
