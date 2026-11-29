module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedRootTargetsV1

/-! A genuine tag-4 leaf is introduced at the original raw root tape,
with the observed endpoint windows in the original body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedRootReportsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

structure StatTypedRootReports (old : Program 5) (leaf : Nat → Program 3)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx ty q payload r : OTerm α) : Prop where
  raw : D B Γ (programGraph old (suc z) ![ctx,ty,q,rootWitnessTerm payload,r])
  slot : D B Γ (programGraph (frameSlot 0 1) payload ![q,rootWitnessTerm payload,r])
  guard : D B Γ (bit (guard 4 1) ![q,payload,r])
  leaf : D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r])

def OpenStatTypedRootReports : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (leaves : Nat → Program 3),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r f ann label bs es kept removed added : OTerm α),
      let payload := statReplayPayload kept removed added
      D B Γ (eqn q (labelOutput f ann (suc label) bs es)) →
      D B Γ (bit (leaves 4) ![q,payload,r]) →
      LabelEndpointReports B Γ V (coveredMemoWindow C s rawBase rawT V) (strictSealedWindow C s base T) ctx ty q r →
      StatTypedRootReports raw leaf B Γ ctx ty q payload r

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTypedRootReportsTargetsV1
