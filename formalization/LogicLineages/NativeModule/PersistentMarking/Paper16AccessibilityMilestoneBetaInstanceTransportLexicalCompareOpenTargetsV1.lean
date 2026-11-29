module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (requireFlag eqRequirements)

def OpenLexicalCompare : Prop :=
  ∀ (arity : Nat) (L R arm : Program arity)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tape : Fin arity → OTerm α) (left right need : OTerm α),
    D B Γ (programGraph L left tape) →
    D B Γ (programGraph R right tape) →
    (D B Γ (programGraph (requireFlag (eqRequirements L R) arm) (suc need) tape) ↔
      D B Γ (eqn left right ⊓ programGraph arm (suc need) tape))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenTargetsV1
