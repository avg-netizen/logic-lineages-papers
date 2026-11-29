module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoThinLiftGapProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchMemoThinSuccessorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOptionOpenProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter currentKey binaryAfter)
open NumberedWindowInternalAuxExchangeMemoThinLiftGapProof (pairRelabel)
open NumberedWindowInternalAuxMeasureStepTargets (measureUpdate shapeCheck earlierAt certain measureAt)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase namedMeasurePair)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalCoverSelectedGrammarOptionOpenProof
  (exact_ObservedSelectedTerms exact_OpenSelectedGrammarFactoredScratch)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalScratchMemoThinSuccessorProof (exact_OpenSelectedMemoSuccessor)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (packedBody packedBodyRename unaryRename rawConsRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverTargetsV1

attribute [local irreducible] programGraph

private theorem leftZero {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    {n : Nat} (p q : Program n) (xs : Fin n → OTerm α)
    (zero : D B Γ (programGraph p z xs)) :
    D B Γ (programGraph (conjunction p q) z xs) := by
  let F := programGraph (conjunction p q) (suc z) xs
  apply conjunctionReject p q xs
  obtain ⟨both⟩ := conjunctionRecover p q xs (body := B) (Gamma := F :: Γ)
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨bad⟩ := valueUnique p (suc z) z xs ⟨Derivation.conjunctionLeft both⟩ (withHyp zero F)
  exact ⟨Derivation.implicationIntroduction (sucNeZeroApply bad)⟩

theorem exact_ChosenMeasureNonAux : ChosenMeasureNonAux := by
  intro base B α Γ tag fields m raw different baseMeasure
  let R := measureUpdate base chosenCombine
  let prior := pairTerm (numeral tag) (packedBody fields)
  apply programCases (scratchTable (constantZero 2) R) ![prior,z,z] _
  intro β j Δ old keep table
  simp only [tripleInputsRename,zRelabel,prior,pairRelabel,packedBodyRename,numeralRename] at table
  simp only [raw,unaryRename,rawConsRename,packedBodyRename,numeralRename]
  let fs := fields.map (fun field => field.relabel j)
  let p := pairTerm (numeral tag) (packedBody fs)
  let t := suc p
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  have key : D B Δ (programGraph currentKey t xs) :=
    unaryGraph .succ (.projection 0) t p xs (successorValue ![p]) (projectionValue 0 xs)
  have noShape : D B Δ (unary termShape z t) :=
    exact_OpenLiteralOtherTag 6 tag 4 fs different
  have noCertain : D B Δ (programGraph certain z xs) :=
    leftZero shapeCheck (conjunction (earlierAt 2) (earlierAt 3)) xs
      (unaryGraph termShape currentKey z t xs noShape key)
  have base' := renameInto baseMeasure j Δ keep
  simp only [raw,unaryRename,rawConsRename,packedBodyRename,numeralRename] at base'
  have read := unaryGraph base currentKey (m.relabel j) t xs base' key
  have updated := zeroBranchIntro certain (unaryAfter base currentKey)
    (binaryAfter chosenCombine (measureAt 2) (measureAt 3)) (m.relabel j) xs noCertain read
  have next := exact_OpenSelectedMemoSuccessor R B β Δ (m.relabel j) p old table updated
  exact (NumberedWindowInternalAuxMeasureOpenDataProof.projection R (m.relabel j) t).mpr next

theorem exact_ChosenMeasurePlain : ChosenMeasurePlain := by
  intro F B α Γ tag fields m raw notFree notBound notAux baseMeasure
  let M := actualTermMeasure F
  have freeOff : D B Γ (unary (header 0 2) z raw) :=
    exact_OpenLiteralOtherTag 0 tag 2 fields notFree
  have boundOff : D B Γ (unary (header 1 2) z raw) :=
    exact_OpenLiteralOtherTag 1 tag 2 fields notBound
  have later := zeroBranchIntro (header 1 2) M namedMeasurePair m ![raw] boundOff baseMeasure
  have both : D B Γ (unary (namedMeasureBase M) m raw) :=
    zeroBranchIntro (header 0 2) _ namedMeasurePair m ![raw] freeOff later
  exact exact_ChosenMeasureNonAux (namedMeasureBase M) B α Γ tag fields m notAux both

theorem exact_OpenMeasuredPlainCover : OpenMeasuredPlainCover := by
  intro F V TV s B α Γ tag fields m d w state terms args raw C notFree notBound notAux valid actual
  have mReport := exact_ChosenMeasurePlain F B α Γ tag fields m notFree notBound notAux actual.measure
  have tReport := exact_ObservedSelectedTerms d (headsTerm s α) (typesTerm s α) w state terms args
    actual.grammar.observedScope
  have scratch := exact_OpenSelectedGrammarFactoredScratch _ _ s m d w terms raw
    valid mReport actual.pair tReport
  exact ⟨scratch.2,actual.grammar.ownKey⟩

#print axioms exact_ChosenMeasureNonAux
#print axioms exact_ChosenMeasurePlain
#print axioms exact_OpenMeasuredPlainCover
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverProofV1
