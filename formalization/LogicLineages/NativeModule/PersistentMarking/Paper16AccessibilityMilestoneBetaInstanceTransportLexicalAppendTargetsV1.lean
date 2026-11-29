module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)

def requirementAppend {α : Type} (left right joined : OTerm α) : Formula α :=
  graph2 append joined left right

def lexicalAppend {α : Type} (left right joined ctx : OTerm α) : Formula α :=
  (requirementAppend left right joined).imp
    (((requirementsHold left ctx ⊓ requirementsHold right ctx).imp (requirementsHold joined ctx)) ⊓
      ((requirementsHold joined ctx).imp (requirementsHold left ctx ⊓ requirementsHold right ctx)))

def lexicalAppendMatrix {α : Type} (left : OTerm α) : Formula (α ⊕ Fin 3) :=
  lexicalAppend (left.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))

def lexicalAppendAt {α : Type} (left : OTerm α) : Formula α :=
  allBlock (lexicalAppendMatrix left)

def lexicalAppendPredicate {α : Type} : Formula (α ⊕ Fin 1) :=
  lexicalAppendAt (.var (.inr 0))

def lexicalAppendBelow {α : Type} (left : OTerm α) : Formula α :=
  below lexicalAppendPredicate left

def LexicalAppendStep : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left : OTerm α),
    D B Γ (lexicalAppendBelow left) → D B Γ (lexicalAppendAt left)

def OpenLexicalAppend : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left : OTerm α),
    D B Γ (lexicalAppendAt left)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1
