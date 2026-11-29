module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target d36dd7ee5365bc9aba232f399d56e9896346af2facf48e7f56539f89dd6fa843. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (quintInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1 (exact_OpenActualWrappedWitnessFuel)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2 (boundedContextFacts)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextOutputOpen exact_BoundedContextWitnessFromStep)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)

attribute [local irreducible] programGraph

theorem exact_BoundedContextWitnessFromGrammar : BoundedContextWitnessFromStep := by
  intro S K W A c Q step
  let B := sourceBody A.presentation c
  intro α Γ ctx ty q incoming r cap bound goal qW rW accepted qCap rCap given use
  apply programCases wrappedFuelLoop ![cap,cap] goal
  intro β j Δ out keep report
  rw [binaryInputsRename] at report
  let N := cap.relabel j
  let b := bound.relabel j
  have stored := renameInto given j Δ keep
  rw [unaryRename] at stored
  have asActual := exact_OpenActualWrappedWitnessFuel B β Δ N out report
  have same := valueUnique wrappedWitnessProgram out b ![N] asActual stored
  have exactFund := outputTransport wrappedFuelLoop out b ![N,N] same report
  have qQ := renameInto qW j Δ keep
  have rQ := renameInto rW j Δ keep
  simp only [windowRename] at qQ rQ
  have original := renameInto accepted j Δ keep
  simp only [programRename,quintInputsRename,sucRelabel,zRelabel] at original
  have qLower := renameInto qCap j Δ keep
  have rLower := renameInto rCap j Δ keep
  simp only [orderRename] at qLower rLower
  let v : Fin 7 → OTerm β := ![ctx.relabel j,ty.relabel j,q.relabel j,r.relabel j,N,N,b]
  have full := andI qQ (andI rQ (andI original
    (andI (rightSuccessor _ _ qLower) (andI (rightSuccessor _ _ rLower)
      (andI ⟨equalToNext (refl N)⟩ exactFund)))))
  have found := exact_BoundedContextWitnessFromStep Q A.raw step (incoming.relabel j) v
    (by simp only [boundedContextFacts,v]; exact full)
  apply boundedContextOutputOpen A.raw (ctx.relabel j) (ty.relabel j) (q.relabel j) (r.relabel j) b
    (goal.relabel j) found
  intro γ k Ω fresh stay good
  let ren := k ∘ j
  have carry : ∀ p ∈ Γ, p.relabel ren ∈ Ω := by
    intro p mem
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p mem)
  have done := use γ ren Ω fresh carry
    (by simpa only [ren,Term.relabel_relabel] using andL good)
    (by simpa only [ren,b,Term.relabel_relabel] using andR good)
  simpa only [ren,formulaRelabelComposition] using done

#print axioms exact_BoundedContextWitnessFromGrammar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepProofV1
