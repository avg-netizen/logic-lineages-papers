module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeValue normalizeAccept)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue)
open ID1Completion.InternalControlGraphValueProof (equalsOneZeroValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseFieldParser (atRaw nextRaw)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (requirementRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalPhysicalRoute : OpenLexicalPhysicalRoute := by
  intro F B α Γ tag arity fields before after arm prior old output size distinct key
  let q := rawCons (numeral tag) (packedBody fields)
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  induction before with
  | nil =>
    let checker := atRaw (header tag arity)
    let next := requirementRoute F after
    have accepted : D B Γ (unary (header tag arity) (suc z) q) := by
      change D B Γ (unary (nodeGood (literal 1 tag) arity) (suc z) q)
      rw [← size]
      exact (packedNode (literal 1 tag) (numeral tag) fields (literalGraph tag ![q])).1
    have tested : D B Γ (programGraph checker (suc z) xs) :=
      unaryValue (header tag arity) nextRaw (suc z) q xs accepted key
    have confirm := normalizeAccept checker xs tested
    exact ⟨successorBranchElim (normalize checker) next arm output z xs confirm,
      successorBranchIntro (normalize checker) next arm output z xs confirm⟩
  | cons item rest ih =>
    rcases item with ⟨test,count,run⟩
    let checker := atRaw (header test count)
    let next := requirementRoute F (rest ++ (tag,arity,arm) :: after)
    have different : tag ≠ test := fun equal =>
      distinct (test,count,run) (by simp) equal.symm
    have miss : D B Γ (unary (header test count) z q) :=
      exact_OpenLiteralOtherTag test tag count fields different
    have tested : D B Γ (programGraph checker z xs) :=
      unaryValue (header test count) nextRaw z q xs miss key
    have reject := normalizeValue checker z z xs equalsOneZeroValue tested
    have trailing := ih (fun entry mem => distinct entry (List.mem_cons_of_mem _ mem))
    exact (Iff.intro (zeroBranchElim (normalize checker) next run output xs reject)
      (zeroBranchIntro (normalize checker) next run output xs reject)).trans trailing

#print axioms exact_OpenLexicalPhysicalRoute

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1
