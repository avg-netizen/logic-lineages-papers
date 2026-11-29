module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Frozen target SHA-256 c04e6692654e0cff467ddd31463d90f10f44b13a27349340e2c078abc65a3680. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalDirectBoundaryGuardsTargets (typedScratch)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (addressSlots candidateScratch scratchBag coordinateBag)
open Paper16AccessibilityMilestoneWrappedJoinedSelectScratchProofV1 (exact_OpenTypedMappedScratch)
open Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 510000 in
theorem exact_OpenStatCanonicalCoordinate : OpenStatCanonicalCoordinate := by
  intro i Q L types extras G reader stable B α Γ ctx ty seed selected slot raw mapped sorted coord
    scalars constructor least read parsed mapRun sortRun packRun
  let x := addressTerm ctx ty seed
  let y := addressTerm ctx ty selected
  let parsedReader := applyUnary parsedPayload reader
  let mappedReader : Program 1 := .composition (addressSlots G types) ![parsedReader,rawContext]
  let candidate := candidateScratch G types reader
  let scratch := scratchBag i G types extras
  have atContext : D B Γ (unary rawContext ctx x) := (literalAddress ctx ty seed).2.1
  have decoded := makeUnary parsedPayload reader raw x slot parsed read
  have mapAt : D B Γ (unary mappedReader mapped x) := by
    apply compositionValue (addressSlots G types) ![parsedReader,rawContext] mapped ![x] ![raw,ctx] mapRun
    exact fun j => Fin.cases decoded (Fin.cases atContext (fun k => Fin.elim0 k)) j
  have candidateAt : D B Γ (unary candidate sorted x) :=
    makeUnary sort mappedReader sorted x mapped sortRun mapAt
  have valid := exact_OpenTypedMappedScratch i G types B α Γ ctx raw mapped sorted scalars mapRun sortRun
  have accepted := makeUnary (typedScratch i) candidate (suc z) x sorted valid candidateAt
  have rawScratch : D B Γ (unary scratch sorted x) :=
    successorBranchIntro (applyUnary (typedScratch i) candidate) (constantZero 1) candidate sorted z ![x]
      accepted candidateAt
  have selectedScratch : D B Γ (unary scratch sorted y) :=
    stable extras B α Γ ctx ty seed selected sorted constructor least rawScratch
  exact ⟨selectedScratch,makeUnary repack scratch coord y sorted packRun selectedScratch⟩

#print axioms exact_OpenStatCanonicalCoordinate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesProofV1
