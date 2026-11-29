module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1

/-! Pass any checked tail relation below the shared physical local prefix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1 (prefixState)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (matrixContextAt OpenLexicalMatrixContextPush)

def prefixContext (R : Program 2) : Program 4 :=
  .composition R ![.projection 0,prefixState]

def PrefixContextRows : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst state : OTerm α),
    G B Γ prefixState state ![input,depth,src,dst] →
    (Nonempty (Derivation B Γ (matrixContextAt (prefixContext R) input depth src dst)) ↔
      G B Γ R (suc z) ![input,state])

def PrefixContextInit : Prop :=
  ∀ (R : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input src dst : OTerm α),
    G B Γ R (suc z) ![input,rawCons src dst] →
    Nonempty (Derivation B Γ (matrixContextAt (prefixContext R) input z src dst))

def PrefixContextPush : Prop := ∀ R, OpenLexicalMatrixContextPush (prefixContext R)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1
