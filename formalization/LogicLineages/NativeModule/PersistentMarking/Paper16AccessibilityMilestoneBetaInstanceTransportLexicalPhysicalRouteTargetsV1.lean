module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldParser (nextRaw)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (requirementRoute)

def OpenLexicalPhysicalRoute : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag arity : Nat) (fields : List (OTerm α))
    (before after : List (Nat × Nat × Program 4)) (arm : Program 4)
    (prior old output : OTerm α),
    fields.length = arity →
    (∀ entry ∈ before, entry.1 ≠ tag) →
    D B Γ (programGraph nextRaw (rawCons (numeral tag) (packedBody fields)) ![prior,old,z,z]) →
    (D B Γ (programGraph (requirementRoute F (before ++ (tag,arity,arm) :: after))
        output ![prior,old,z,z]) ↔
      D B Γ (programGraph arm output ![prior,old,z,z]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteTargetsV1
