module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyLowerTargetsV2

/-! Physical per-domain retyped owners on the unchanged five-input Select
tape. The original Lower compares their actual independent typed leasts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (lowerSeed selectAddress selectTyped)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectOwnerTerm)

def SelectOwnerRawSeedGraph : Prop :=
  ∀ (σ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r f ann label bases extras : OTerm α),
    D B Γ (eqn q (labelOutput f ann (suc label) bases extras)) →
    D B Γ (programGraph (lowerSeed σ) (rawSelectOwnerTerm f label bases extras σ) ![ctx,ty,q,w,r])

def SelectOwnerTypedLowerGraphs : Prop :=
  ∀ (i : Program 1) (L G : Program 3) (types : List Nat) (Qc : ConstructorPrograms) (H : Program 2)
    (σ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (source child : OTerm α),
    let arg := selectAddress G σ (lowerSeed σ)
    D B Γ (programGraph arg child xs) →
    D B Γ (programGraph (endpointAddress L 2) source xs) →
    D B Γ (typedAt H (formulaType σ) child) →
    D B Γ (Accepted (canonicalLower i G types Qc) child source) →
    D B Γ (programGraph (selectTyped H σ arg) (suc z) xs) ∧
    D B Γ (programGraph (.composition (canonicalLower i G types Qc) ![arg,endpointAddress L 2]) (suc z) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerTargetsV1
