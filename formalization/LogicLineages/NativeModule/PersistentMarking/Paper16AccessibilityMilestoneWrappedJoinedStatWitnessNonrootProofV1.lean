module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 7b430c5742300a59a373752d3469d051720a7f3eeda2a013edb930504886f052. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1 (exact_OpenStatWitnessWrapCons)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenStatWitnessNonroot : OpenStatWitnessNonroot := by
  intro B α Γ binders d tail w leaf q r cell wrapped
  apply exact_OpenStatWitnessWrapCons B α Γ binders d tail leaf w _ cell wrapped
  intro β j Δ inner _ _ shape
  let left := q.relabel j
  let right := r.relabel j
  let witness := lambdaWitnessTerm inner
  let tape : Fin 3 → OTerm β := ![left,witness,right]
  have known : D B Δ (programGraph rootTest z tape) :=
    onTape (nodeGood (literal 1 0) 1) 1 z tape (exact_OpenLiteralOtherTag 0 1 1 [inner] (by decide))
  rw [programRename,tripleInputsRename,zRelabel]
  exact inputsTransport rootTest z tape ![left,w.relabel j,right]
    (fun i => Fin.cases ⟨refl left⟩ (Fin.cases (shape.map symm) (Fin.cases ⟨refl right⟩ (fun k => Fin.elim0 k))) i)
    known

#print axioms exact_OpenStatWitnessNonroot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootProofV1
