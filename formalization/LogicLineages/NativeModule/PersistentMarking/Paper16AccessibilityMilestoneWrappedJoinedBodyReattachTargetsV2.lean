module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1

/-! The actual joined consumers keep their installed source body. Their
root callbacks may depend on the literal typing of that same body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalLiteralFunctionGuardInversionProof (Parts)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleCopyHeadRowsTargetsV2 (CopyRootAt)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1 (SelectRootAt)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)

def FiveLocalRootReattachmentsAt (B : Positive (Fin 1)) (old wrapped : Program 5) (leaf : Nat → Program 3) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload : OTerm α) (tag arity : Nat) (fields : List (OTerm α)),
    tag ≤ 4 → (tag,arity) ∈ shapes → fields.length = arity →
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn payload (rawCons (numeral tag) (packedBody fields))) →
    D B Γ (bit (guard tag arity) ![q,payload,r]) →
    D B Γ (bit (leafAtAuxiliary leaf tag) ![q,payload,r]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def ChildRawReattachmentAt (B : Positive (Fin 1)) (old wrapped : Program 5) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α))
    (ctx ty q w r d e f a child d' e' g a' : OTerm α),
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r]) →
    Parts B Γ q w r d e f a child d' e' g a' →
    D B Γ (programGraph old (suc z) ![ctx,rawCons d e,f,child,g]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,rawCons d e,f,child,g])

def RawReattachFromFiveRootsAt : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (other : Program 3) (rawBase base : Program 2) (rawT V T cv tv i : Program 1)
    (W L : Program 3) (H : Program 2) (Qc : ConstructorPrograms) (B : Positive (Fin 1)),
    let old := guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)
    let wrapped := constructorExt S K C cv tv i W L H Qc old
    FiveLocalRootReattachmentsAt B old wrapped leaf →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def ChildReattachFromFiveRootsAt : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (other : Program 3) (rawBase base : Program 2) (rawT V T cv tv i : Program 1)
    (W L : Program 3) (H : Program 2) (Qc : ConstructorPrograms) (B : Positive (Fin 1)),
    let old := guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)
    let wrapped := constructorExt S K C cv tv i W L H Qc old
    FiveLocalRootReattachmentsAt B old wrapped leaf → ChildRawReattachmentAt B old wrapped

def StatRootAt (B : Positive (Fin 1)) (old wrapped : Program 5) (leaf : Nat → Program 3) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r payload part : OTerm α),
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn payload (rawCons (numeral 4) (packedBody [part]))) →
    D B Γ (bit (guard 4 1) ![q,payload,r]) →
    D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def LocalRootsFromSelectCopyAt : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (A : InstalledWindow S K (sourceWindow K))
    (c : Nat) (old : Program 5) (leaf : Nat → Program 3),
    let B := sourceBody A.presentation c
    let wrapped := A.raw
    (∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r label : OTerm α),
      D B Γ (eqn w (rootWitnessTerm (markPayload label))) →
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])) →
    (∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (eqn w (rootWitnessTerm (lowerPayload : OTerm α))) →
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])) →
    SelectRootAt A c old → CopyRootAt old wrapped → StatRootAt B old wrapped leaf →
    FiveLocalRootReattachmentsAt B old wrapped leaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2
