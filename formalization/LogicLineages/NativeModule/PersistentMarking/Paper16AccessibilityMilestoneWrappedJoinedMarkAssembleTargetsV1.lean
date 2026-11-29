module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerAssembleTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1

/-! Mark's exact positive wrapper guard at its two real selected leasts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkAssembleTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2 (constructorProgramsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (extraSlots scratchBag coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted rankSame labelEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

def MarkLabelAtHeaders : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty src dst : OTerm α),
    D B Γ (unary (header 4 2) (suc z) src) →
    D B Γ (unary (header 5 5) (suc z) dst) →
    D B Γ (Accepted labelEarlier (addressTerm ctx ty dst) (addressTerm ctx ty src))

def ExtraScratchZeroAtEmptyRawSlot : Prop :=
  ∀ (i : Program 1) (G : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x ctx : OTerm α),
    D B Γ (unary rawContext ctx x) →
    D B Γ (unary extraSlots z x) →
    D B Γ (unary (scratchBag i G types true) z x)

structure SelectedMarkBags (i : Program 1) (G : Program 3) (types : List Nat)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (x y base coord : OTerm α) : Prop where
  baseX : D B Γ (unary (scratchBag i G types false) base x)
  baseY : D B Γ (unary (scratchBag i G types false) base y)
  extraY : D B Γ (unary (scratchBag i G types true) z y)
  coordX : D B Γ (unary (coordinateBag i G types false) coord x)
  coordY : D B Γ (unary (coordinateBag i G types false) coord y)

def ConstructorMarkFromSelectedReports : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (Q L : Program 3)
    (H : Program 2) (raw : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r label src dst base coord : OTerm α),
    let Qc := constructorProgramsAt S K i Q L
    let x := addressTerm ctx ty src
    let y := addressTerm ctx ty dst
    D B Γ (eqn w (rootWitnessTerm (markPayload label))) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (programGraph L (suc src) ![ctx,ty,q]) →
    D B Γ (programGraph L (suc dst) ![ctx,ty,r]) →
    D B Γ (Accepted (rankSame Qc) y x) → D B Γ (Accepted labelEarlier y x) →
    SelectedMarkBags i (guardedChildLeast Q L) (K.map encodeTy) B Γ x y base coord →
    D B Γ (programGraph (constructorExt S K C cv tv i Q L H Qc raw) (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkAssembleTargetsV1
