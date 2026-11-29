module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1 (requirementAppend)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (joinRequirements)

def lexicalJoinReport {α : Type} (left right joined : OTerm α) : Formula α :=
  graph2 joinRequirements (suc joined) (suc left) (suc right)

def OpenLexicalJoinReport : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right joined : OTerm α),
    D B Γ (lexicalJoinReport left right joined) ↔ D B Γ (requirementAppend left right joined)

def OpenLexicalJoinHolds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (left right joined ctx : OTerm α),
    D B Γ (lexicalJoinReport left right joined) →
    (D B Γ (requirementsHold joined ctx) ↔
      D B Γ (requirementsHold left ctx ⊓ requirementsHold right ctx))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1
