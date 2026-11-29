module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedSlotTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeListPartsTargetsV1

/-! For the original recursive sparse-list exchange column, preserve the
decoded argument address list under same-context typed child transport.
Each endpoint retains its own lexical list type and sparse parser result. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress addressSlots)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (exchangeProjection)

def LexicalChildAddressTransfer (s : Settings) (F Decl DA R TV HV : Program 1)
    (head : Program 2) (L : Program 3) (types : List Nat) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx a b t u address : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx a t) →
    D B Γ (lexicalReport P ctx b u) →
    D B Γ (programGraph (exchangeProjection true head Decl rawExchangeBag) (suc z) ![a,b]) →
    D B Γ (programGraph (exchangeProjection true head Decl rawExchangeBag) (suc z) ![b,a]) →
    D B Γ (programGraph (childAddress L types) address ![ctx,a]) →
    D B Γ (programGraph (childAddress L types) address ![ctx,b])

def OpenLexicalExchangeAddressSlots : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (head : Program 2)
    (L : Program 3) (types : List Nat),
    LexicalChildAddressTransfer s F Decl DA R TV HV head L types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx left right leftTy rightTy leftScratch rightScratch x y : OTerm α),
      let A := typedArgsPrograms s F Decl DA R TV HV
      D B Γ (lexicalReport A ctx left leftTy) →
      D B Γ (lexicalReport A ctx right rightTy) →
      D B Γ (parserGraph (suc leftScratch) left) →
      D B Γ (parserGraph (suc rightScratch) right) →
      D B Γ (programGraph (exchangeProjection false head Decl rawExchangeBag) (suc z) ![left,right]) →
      D B Γ (programGraph (exchangeProjection false head Decl rawExchangeBag) (suc z) ![right,left]) →
      D B Γ (programGraph (addressSlots L types) x ![leftScratch,ctx]) →
      D B Γ (programGraph (addressSlots L types) y ![rightScratch,ctx]) →
      D B Γ (eqn x y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldTargetsV1
