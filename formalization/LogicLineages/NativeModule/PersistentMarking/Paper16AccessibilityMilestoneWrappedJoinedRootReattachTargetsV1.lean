module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1

/-! Arbitrary accepted original raw tapes reattach to the constructor
extension once the five guarded constructor roots have their local positive
callbacks at the same physical tape. Other roots and all nonroot witnesses
are paid directly. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1 (ChildRawReattachment)

def FiveLocalRootReattachments (old wrapped : Program 5) (leaf : Nat → Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload : OTerm α) (tag arity : Nat) (fields : List (OTerm α)),
    tag ≤ 4 → (tag,arity) ∈ shapes → fields.length = arity →
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn payload (rawCons (numeral tag) (packedBody fields))) →
    D B Γ (bit (guard tag arity) ![q,payload,r]) →
    D B Γ (bit (leafAtAuxiliary leaf tag) ![q,payload,r]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def RawReattachFromFiveRoots : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (other : Program 3) (rawBase base : Program 2) (rawT V T cv tv i : Program 1)
    (W L : Program 3) (H : Program 2) (Qc : ConstructorPrograms),
    let old := guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)
    let wrapped := constructorExt S K C cv tv i W L H Qc old
    FiveLocalRootReattachments old wrapped leaf →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def ChildReattachFromFiveRoots : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (leaf : Nat → Program 3)
    (other : Program 3) (rawBase base : Program 2) (rawT V T cv tv i : Program 1)
    (W L : Program 3) (H : Program 2) (Qc : ConstructorPrograms),
    let old := guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)
    let wrapped := constructorExt S K C cv tv i W L H Qc old
    FiveLocalRootReattachments old wrapped leaf → ChildRawReattachment old wrapped

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1
