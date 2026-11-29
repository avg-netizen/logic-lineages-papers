module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalCoverLexicalSlotTargets (dropContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonTail singletonContext)

def OpenLexicalSingletonContextCases : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth src dst : OTerm α) (goal : Formula α),
    D B Γ (matrixContextAt (singletonContext P) arg depth src dst) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (srcTail dstTail dom : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixContextAt (prefixContext (singletonTail P)) (arg.relabel j) (depth.relabel j)
        (src.relabel j) (dst.relabel j)) →
      D B Δ (programGraph dropContext srcTail ![depth.relabel j,src.relabel j]) →
      D B Δ (programGraph dropContext dstTail ![depth.relabel j,dst.relabel j]) →
      D B Δ (eqn srcTail (rawCons dom dstTail)) →
      D B Δ (lexicalReport P dstTail (arg.relabel j) dom) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenLexicalSingletonContextIntro : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg dom dst : OTerm α),
    D B Γ (lexicalReport P dst arg dom) →
    D B Γ (matrixContextAt (singletonContext P) arg z (rawCons dom dst) dst)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextTargetsV1
