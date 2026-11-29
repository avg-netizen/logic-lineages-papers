module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1

/-! Install a physically opened Select check on the unchanged original raw
tape. The exact same scope formula controls all four enclosing wrappers. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

def SelectWrapperFromPhysicalRoute : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (Q L : Program 3)
    (H : Program 2) (Qc : ConstructorPrograms) (old : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload flag index domains : OTerm α),
    let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
    let test := compiledSelect i L (guardedChildLeast Q L) K Qc H
    D B Γ (programGraph old (suc z) xs) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains]))) →
    D B Γ (programGraph (guard 2 3) (suc z) ![q,payload,r]) →
    (∀ Δ : List (Formula α), (∀ f ∈ Γ, f ∈ Δ) →
      D B Δ (programGraph cv (suc z) ![ctx]) →
      D B Δ (programGraph tv (suc z) ![ty]) →
      D B Δ (programGraph test (suc z) xs)) →
    D B Γ (programGraph (constructorExt S K C cv tv i Q L H Qc old) (suc z) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectWrapperTargetsV1
