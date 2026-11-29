module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontWindowOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomTapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (successorValue)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (tagReject)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeProofV1 (exact_OpenFiniteResultBase)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
  (contextParsed variableResult variableFrontWindow variableWindowValue)
open Paper16AccessibilityMilestoneVariableFrontWindowOpenProofV2 (exact_OpenVariableFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow boundWindowValue)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1 (exact_OpenBoundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2 (exact_OpenBottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1 (nullaryHead emptyField closedContextCall)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierSeed)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
  (lambdaFormationBase lambdaFormationDomain lambdaFormationBody)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (typeFront atomTypeFront)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow lambdaTag clipOne)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 590000 in
theorem exact_OpenFormedAtomBaseTape : OpenFormedAtomBaseTape := by
  intro s seed T B α Γ ctx ty parsed parse allowed grammar base
  let E := earlierSeed seed T
  let F := lambdaFormationBase s E T
  let inner := typeFront 3 1 F
  let atom := atomTypeFront F
  let clip := lambdaClipWindow atom
  let bound := boundFrontWindow T clip
  let free := variableFrontWindow T bound
  let out := suc ty
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (exact_OpenFiniteResultBase s free B α Γ ctx (namedTerm 0 ty i) ty).mpr
      ⟨exact_OpenVariableFrontWindow T bound B α Γ ctx ty i parsed parse allowed,grammar⟩
  · intro i slot
    let raw := namedTerm 1 ty i
    have no0 : D B Γ (unary (header 0 2) z raw) :=
      exact_OpenLiteralOtherTag 0 1 2 [ty,i] (by decide)
    have row := (exact_OpenBoundFrontWindow T clip B α Γ ctx ty i parsed ty parse).mpr
      ⟨allowed,slot,⟨refl ty⟩⟩
    have chosen : D B Γ (programGraph free out ![ctx,raw]) :=
      zeroBranchIntro (onRaw (header 0 2)) bound (variableWindowValue T) out ![ctx,raw]
        (liftRawReport _ ctx raw z no0) row
    exact (exact_OpenFiniteResultBase s free B α Γ ctx raw ty).mpr ⟨chosen,grammar⟩
  · let raw := typeLeafTerm ty
    let xs : Fin 2 → OrdinaryArithmetic.Term α := ![ctx,raw]
    have no0 : D B Γ (unary (header 0 2) z raw) := exact_OpenLiteralOtherTag 0 3 2 [ty] (by decide)
    have no1 : D B Γ (unary (header 1 2) z raw) := exact_OpenLiteralOtherTag 1 3 2 [ty] (by decide)
    have no2 : D B Γ (unary (header 2 2) z raw) := exact_OpenLiteralOtherTag 2 3 2 [ty] (by decide)
    have no4 : D B Γ (unary (header 4 2) z raw) := exact_OpenLiteralOtherTag 4 3 2 [ty] (by decide)
    have no5 : D B Γ (unary (header 5 5) z raw) := exact_OpenLiteralOtherTag 5 3 5 [ty] (by decide)
    let C := conjunction (emptyField 3) (emptyField 4)
    have notNullary : D B Γ (unary nullaryHead z raw) :=
      zeroBranchIntro (header 4 2) (conjunction (header 5 5) C) (emptyField 1) z ![raw] no4
        (rejectLeft (header 5 5) C ![raw] no5)
    let bottom := bottomFrontWindow T seed
    have ordinary : D B Γ (programGraph E out xs) :=
      zeroBranchIntro (onRaw nullaryHead) bottom (branch contextParsed (constantZero 2) (closedContextCall bottom))
        out xs (liftRawReport _ ctx raw z notNullary)
        (exact_OpenBottomFrontWindow T seed B α Γ ctx ty parsed parse allowed)
    let lam := branch (normalize (lambdaFormationDomain s T)) (constantZero 2) (lambdaFormationBody s E T)
    have formation : D B Γ (programGraph F out xs) :=
      zeroBranchIntro (onRaw (header 2 2)) E lam out xs (liftRawReport _ ctx raw z no2) ordinary
    have yes : D B Γ (unary (literal 1 3) (numeral 3) raw) := literalGraph 3 ![raw]
    have shape := packedNode (literal 1 3) (numeral 3) [ty] yes
    have value : D B Γ (programGraph variableResult out xs) :=
      liftRawReport _ ctx raw out (makeUnary .succ (field 0) out raw ty (successorValue ![ty]) shape.2.1)
    have selected : D B Γ (programGraph (branch F (constantZero 2) variableResult) out xs) :=
      successorBranchIntro F (constantZero 2) variableResult out ty xs formation value
    have first : D B Γ (programGraph inner out xs) :=
      successorBranchIntro (onRaw (header 3 1)) F (branch F (constantZero 2) variableResult)
        out z xs (liftRawReport _ ctx raw (suc z) shape.1) selected
    have atoms : D B Γ (programGraph atom out xs) :=
      zeroBranchIntro (onRaw (header 1 2)) inner (branch inner (constantZero 2) variableResult)
        out xs (liftRawReport _ ctx raw z no1) first
    obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 3) (packedBody [ty])
    have tag : D B Γ (unary cellHead (numeral 3) raw) := ⟨.conjunctionLeft (.conjunctionRight cell)⟩
    have noLambda : D B Γ (unary lambdaTag z raw) := tagReject cellHead 3 2 (by decide) raw tag
    have clipped : D B Γ (programGraph clip out xs) :=
      zeroBranchIntro (onRaw lambdaTag) atom (clipOne atom) out xs
        (liftRawReport _ ctx raw z noLambda) atoms
    have carried : D B Γ (programGraph bound out xs) :=
      zeroBranchIntro (onRaw (header 1 2)) clip (boundWindowValue T) out xs
        (liftRawReport _ ctx raw z no1) clipped
    have final : D B Γ (programGraph free out xs) :=
      zeroBranchIntro (onRaw (header 0 2)) bound (variableWindowValue T) out xs
        (liftRawReport _ ctx raw z no0) carried
    exact (exact_OpenFiniteResultBase s free B α Γ ctx raw ty).mpr ⟨final,grammar⟩

#print axioms exact_OpenFormedAtomBaseTape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerAtomTapeProofV1
