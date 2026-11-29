module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsMapSingletonTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCoordinatesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

/-! The original common base and both FAbs extra tapes, mapped and sorted
in one source body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (sort)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots childAddress)

structure FAbsSlotStreams (G : Program 3) (types : List Nat) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (ctx fresh : OTerm α)
    (raw mapped sorted packed : Fin 3 → OTerm α) (singleton : OTerm α) : Prop where
  maps : ∀ k, D B Γ (programGraph (addressSlots G types) (mapped k) ![raw k,ctx])
  sorts : ∀ k, D B Γ (unary sort (sorted k) (mapped k))
  repacks : ∀ k, D B Γ (unary repack (packed k) (sorted k))
  inserted : D B Γ (consGraph singleton fresh z)
  appended : D B Γ (appendGraph (mapped 2) (mapped 1) singleton)

def OpenFAbsSlotStreams : Prop :=
  ∀ (G : Program 3) (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty arg least base old inserted joined : OTerm α) (goal : Formula α),
    let fresh := addressTerm ctx ty least
    let raw : Fin 3 → OTerm α := ![base,old,joined]
    D B Γ (consGraph inserted arg z) →
    D B Γ (appendGraph joined old inserted) →
    D B Γ (programGraph (childAddress G types) fresh ![ctx,arg]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mapped sorted packed : Fin 3 → OTerm β)
      (singleton : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      FAbsSlotStreams G types B Δ (ctx.relabel j) (fresh.relabel j) (fun k => (raw k).relabel j)
        mapped sorted packed singleton →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsStreamsTargetsV1
