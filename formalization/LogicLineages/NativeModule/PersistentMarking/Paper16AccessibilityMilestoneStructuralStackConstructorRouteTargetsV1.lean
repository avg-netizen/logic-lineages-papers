module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Read and rebuild the exact physical constructor arm of a raw-rank row. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (rawConstructorRows)

def rawConstructorArity : Fin 7 → Nat := ![2,2,2,1,2,5,4]

def RawConstructorRoute : Prop :=
  ∀ (fallback : Program 4) (arms : Fin 7 → Program 4) (tag : Fin 7)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old out : OTerm α) (fields : List (OTerm α)),
    let xs : Fin 4 → OTerm α := ![prior,old,z,z]
    fields.length = rawConstructorArity tag →
    G B Γ currentKey (rawCons (numeral tag.val) (packedBody fields)) xs →
    (G B Γ (rawConstructorRows fallback arms) out xs ↔ G B Γ (arms tag) out xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackConstructorRouteTargetsV1
