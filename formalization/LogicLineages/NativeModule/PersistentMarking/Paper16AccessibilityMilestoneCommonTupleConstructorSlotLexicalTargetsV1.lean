module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalSparseSlotTargetsV1

/-! Rebuild the actual typed lexical parent after replacing a same-type
child at a physical sparse-list context. No target parent typing premise. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenLexicalConstructorSlotReplacement : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (numbered extras : Bool) (ctx parentTy head writtenTy stamp fixed front tail childTy
      left right args args' : OTerm α),
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let parent := slotParent numbered extras head writtenTy stamp fixed args
    let moved := slotParent numbered extras head writtenTy stamp fixed args'
    D B Γ (lexicalReport Pl ctx left childTy) →
    D B Γ (lexicalReport Pl ctx right childTy) →
    D B Γ (lexicalReport Pl ctx parent parentTy) →
    G B Γ sparsePrepend args ![front,rawCons left tail] →
    G B Γ sparsePrepend args' ![front,rawCons right tail] →
    D B Γ (lexicalReport Pl ctx moved parentTy)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalTargetsV1
