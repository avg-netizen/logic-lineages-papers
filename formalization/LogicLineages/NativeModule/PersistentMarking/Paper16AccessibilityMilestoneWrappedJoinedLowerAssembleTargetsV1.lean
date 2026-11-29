module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

/-! The original compiled Lower wrapper is introduced on an arbitrary
physical Lower tape from its exact canonical rank, label and bag reports. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted rankSame labelEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (lowerPayload)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2 (constructorProgramsAt)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

structure SharedLowerBags (i : Program 1) (slot : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (x y base extra coord : OTerm α) : Prop where
  baseX : D B Γ (unary (scratchBag i slot types false) base x)
  baseY : D B Γ (unary (scratchBag i slot types false) base y)
  extraX : D B Γ (unary (scratchBag i slot types true) extra x)
  extraY : D B Γ (unary (scratchBag i slot types true) extra y)
  coordX : D B Γ (unary (coordinateBag i slot types false) coord x)
  coordY : D B Γ (unary (coordinateBag i slot types false) coord y)

def ConstructorLowerFromSelectedReports : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (raw : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r src dst base extra coord : OTerm α),
    let Qc := constructorProgramsAt S K i W₀ L
    let x := addressTerm ctx ty src
    let y := addressTerm ctx ty dst
    D B Γ (eqn w (rootWitnessTerm (lowerPayload : OTerm α))) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
    D B Γ (Accepted (rankSame Qc) y x) → D B Γ (Accepted labelEarlier y x) →
    SharedLowerBags i (guardedChildLeast W₀ L) (K.map encodeTy) B Γ x y base extra coord →
    D B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Qc raw) (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1
