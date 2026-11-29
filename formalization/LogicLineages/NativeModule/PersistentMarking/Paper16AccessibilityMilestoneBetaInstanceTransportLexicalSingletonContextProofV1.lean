module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename quadInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneStructuralStackPrefixContextTargetsV1 (prefixContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropTargetsV1 (matchedDropGuard)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatchedDropProofV1
  (exact_MatchedDropCases exact_MatchedDropContextInit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonTail)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailProofV1
  (exact_OpenLexicalSingletonTailIntro exact_OpenLexicalSingletonTailCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalSingletonContextIntro : OpenLexicalSingletonContextIntro := by
  intro P B α Γ arg dom dst typed
  exact exact_MatchedDropContextInit (singletonTail P) B α Γ arg _ dst
    (exact_OpenLexicalSingletonTailIntro P B α Γ dst arg dom typed)

set_option maxHeartbeats 680000 in
theorem exact_OpenLexicalSingletonContextCases : OpenLexicalSingletonContextCases := by
  intro P B α Γ arg depth src dst goal active use
  let R := singletonTail P
  obtain ⟨formed⟩ := conjunctionRecover (prefixContext R) (matchedDropGuard R) ![arg,depth,src,dst] active
  have shared : D B Γ (matrixContextAt (prefixContext R) arg depth src dst) :=
    ⟨Derivation.conjunctionLeft formed⟩
  apply exact_MatchedDropCases R B α Γ arg depth src dst goal ⟨Derivation.conjunctionRight formed⟩
  intro β j Δ sourceTail destTail keep sourceRead destRead tailGuard
  apply exact_OpenLexicalSingletonTailCases P B β Δ sourceTail destTail (arg.relabel j)
    (goal.relabel j) tailGuard
  intro γ k Ξ binder stay shape typed
  let m := k ∘ j
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  have prefixRead := renameInto shared m Ξ retain
  have fromTail := renameInto sourceRead k Ξ stay
  have toTail := renameInto destRead k Ξ stay
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at prefixRead
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at fromTail toTail
  rw [formulaRelabelComposition]
  exact use γ m Ξ (sourceTail.relabel k) (destTail.relabel k) binder retain prefixRead fromTail toTail shape
    (by simpa only [m,Term.relabel_relabel] using typed)

#print axioms exact_OpenLexicalSingletonContextIntro
#print axioms exact_OpenLexicalSingletonContextCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonContextProofV1
