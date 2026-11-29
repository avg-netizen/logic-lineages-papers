module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

/-! Select the checked Mark and Lower reattachments at their exact literal
witnesses, retaining the original object callbacks at tags 2–4. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelRootsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneWrappedJoinedRootReattachTargetsV1 (FiveLocalRootReattachments)

def ThreeLocalConstructorRootReattachments (old wrapped : Program 5) (leaf : Nat → Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload : OTerm α) (tag arity : Nat) (fields : List (OTerm α)),
    tag ∈ [2,3,4] → (tag,arity) ∈ shapes → fields.length = arity →
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn payload (rawCons (numeral tag) (packedBody fields))) →
    D B Γ (bit (guard tag arity) ![q,payload,r]) →
    D B Γ (bit (leafAtAuxiliary leaf tag) ![q,payload,r]) →
    D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])

def LocalRootsFromMarkLower : Prop :=
  ∀ (old wrapped : Program 5) (leaf : Nat → Program 3),
    (∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r label : OTerm α),
      D B Γ (eqn w (rootWitnessTerm (markPayload label))) →
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])) →
    (∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
      D B Γ (eqn w (rootWitnessTerm (lowerPayload : OTerm α))) →
      D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
      D B Γ (programGraph wrapped (suc z) ![ctx,ty,q,w,r])) →
    ThreeLocalConstructorRootReattachments old wrapped leaf →
    FiveLocalRootReattachments old wrapped leaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelRootsTargetsV1
