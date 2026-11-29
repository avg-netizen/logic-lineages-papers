module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureDispatchProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalCoverNamedLeafMeasureDispatchProof (exact_OpenCoverNamedLeafMeasureDispatch)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase namedMeasurePair)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1 (exact_OpenNamedMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1 (exact_ChosenMeasureNonAux)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atPair (F : Program 1) (bound : Bool) (ty index m : OTerm α)
    (pair : D B Γ (codePair m (suc z) index)) :
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F)))
      m (namedTerm bound.toNat ty index)) := by
  let M := actualTermMeasure F
  let raw := namedTerm bound.toNat ty index
  have fields := exact_OpenCoverNamedLeafMeasureDispatch bound B α Γ ty index z
  have emitted : D B Γ (unary namedMeasurePair m raw) := by
    apply compositionValue pairing ![literal 1 1,field 1] m ![raw] ![suc z,index] pair
    intro i
    exact Fin.cases (literalGraph 1 ![raw]) (Fin.cases fields.2.2.2.2.1 (fun l => Fin.elim0 l)) i
  have decorated : D B Γ (unary (namedMeasureBase M) m raw) := by
    cases bound with
    | false =>
        exact successorBranchIntro (header 0 2) (branch (header 1 2) M namedMeasurePair)
          namedMeasurePair m z ![raw] fields.2.2.2.1 emitted
    | true =>
        have positive := successorBranchIntro (header 1 2) M namedMeasurePair
          m z ![raw] fields.2.2.2.1 emitted
        exact zeroBranchIntro (header 0 2) _ namedMeasurePair m ![raw] (fields.2.2.2.2.2 rfl) positive
  apply exact_ChosenMeasureNonAux (namedMeasureBase M) B α Γ bound.toNat [ty,index] m _ decorated
  cases bound <;> decide

theorem exact_ChosenMeasureNamed : ChosenMeasureNamed := by
  intro F bound B α Γ ty index m raw source
  apply programCases pairing ![suc z,index] _
  intro β j Δ computed keep paired
  simp only [binaryInputsRename,sucRelabel,zRelabel] at paired
  have actual := renameInto source j Δ keep
  simp only [raw,unaryRename,namedRename] at actual ⊢
  have literal : D B Δ (codePair computed (suc z) (index.relabel j)) := paired
  have parallel := exact_OpenNamedMeasure F bound B β Δ (ty.relabel j) (index.relabel j) computed literal
  have key := namedTerm bound.toNat (ty.relabel j) (index.relabel j)
  have original : D B Δ (programGraph (actualTermMeasure F) (m.relabel j) ![key]) := actual
  have introduced : D B Δ (programGraph (actualTermMeasure F) computed ![key]) := parallel
  have eq : D B Δ (eqn computed (m.relabel j)) :=
    valueUnique (actualTermMeasure F) computed (m.relabel j) ![key] introduced original
  exact outputTransport (chosenMeasure (namedMeasureBase (actualTermMeasure F)))
    computed (m.relabel j) ![key] eq (atPair F bound (ty.relabel j) (index.relabel j) computed literal)

#print axioms exact_ChosenMeasureNamed
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedProofV1
