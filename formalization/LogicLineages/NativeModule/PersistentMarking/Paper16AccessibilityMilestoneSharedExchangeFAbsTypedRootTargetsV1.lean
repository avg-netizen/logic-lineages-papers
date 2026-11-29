module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1

/-! Introduce the original FAbs directed root at its exact numbered
source, exact emitted lambda and original typed result window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsTypedRootTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1 (FAbsPhysicalImage)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenFAbsTypedRootIntro : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (leaves origin : Nat → Program 3),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    leaves 5 = transparentFAbsLeaf V origin 5 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton : OTerm α),
    let q := labelOutput f (rawCons dom cod) (suc label) bs es
    let r := fAbsLambdaTerm f dom cod label liftedBs fullEs
    let payload : OTerm α := rawCons (numeral 5) (packedBody [])
    let w := rootWitnessTerm payload
    FAbsPhysicalImage B Γ f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton q r →
    D B Γ (unary V (suc z) (labelOutput f cod label liftedBs fullEs)) →
    LabelEndpointReports B Γ V (coveredMemoWindow C s rawBase rawT V) (strictSealedWindow C s base T) ctx ty q r →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) ∧ D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsTypedRootTargetsV1
