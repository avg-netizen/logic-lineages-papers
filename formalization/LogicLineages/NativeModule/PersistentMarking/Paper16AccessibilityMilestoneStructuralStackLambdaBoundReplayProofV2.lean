module

import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalBoundWindowSelectedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafGrammarWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedResultWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof

/-! Replay the exact bound body on the installed lambda Q. Frozen target SHA-256
`18caeaf140bce5679243bbb04c4c0d9b63c584ff611c197d75a91e37dadef602`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open NumberedWindowInternalCoverHeadWindowTargets (grammarHeadBase)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalBoundBase)
open NumberedWindowInternalCoverLexicalBoundWindowSelectedProof (exact_OpenCoverLexicalBoundWindowSlot)
open NumberedWindowInternalCoverNamedLeafGrammarWindowProof (exact_OpenCoverNamedLeafGrammarWindowK)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNamedResultTargets (namedResultBase)
open NumberedWindowInternalCoverNamedResultWindowProof (exact_OpenCoverNamedResultWindow)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeBase)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell cellEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1 (exact_LexicalResultLambdaChild)
open Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildProofV2 (exact_BoundLambdaChildAtSelectedWindow)
open Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayTargetsV2

attribute [local irreducible] programGraph

theorem exact_BoundLambdaReplay : BoundLambdaReplay := by
  intro s seed T TV V₀ M W codes guards B α Γ ctx bind typ i result V Q raw parent
  let goal := windowAt Q (rawCons bind ctx) typ raw ⊓ eqn result (rawCons bind typ)
  have report : Nonempty (Derivation B Γ goal) := by
    apply exact_LexicalResultLambdaChild s seed T V TV (namedMeasureBase M) B α Γ
      ctx bind raw result goal parent
    intro β j Δ cod keep earlier
    let binder := bind.relabel j
    let c := ctx.relabel j
    let childTy := typ.relabel j
    let index := i.relabel j
    let bodyCtx := rawCons binder c
    let seedBase := grammarHeadBase s (numberedTypeBase s seed)
    let namedBase := namedResultBase seedBase
    let previous := refitGuard s T
    have earlierNamed := earlier.pastWindow
    simp only [raw,namedRename] at earlierNamed
    have slot := exact_OpenCoverLexicalBoundWindowSlot s namedBase previous B β Δ
      bodyCtx childTy index cod earlierNamed
    have member : Nonempty (Derivation B Δ (literalMembership s.types childTy)) :=
      exact_OpenCoverNamedLeafGrammarWindowK true s (lexicalBoundBase namedBase) previous B β Δ
        bodyCtx childTy index cod earlierNamed
    have selected : Nonempty (Derivation B Δ (literalMembership (finiteCodes W) childTy)) := by
      rw [← codes]
      exact member
    obtain ⟨checked,shape⟩ := guards B β Δ childTy selected
    have parent' := renameInto parent j Δ keep
    simp only [windowRename,lambdaRename,raw,namedRename] at parent'
    obtain ⟨bodyRun⟩ := exact_BoundLambdaChildAtSelectedWindow s seed T TV V₀ M B β Δ c binder
      childTy index (result.relabel j) member checked shape slot parent'
    have rhs := exact_OpenCoverNamedResultWindow true s seedBase previous B β Δ
      bodyCtx childTy index cod earlierNamed
    let old := rawCons binder cod
    obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) binder cod
    have tail : Nonempty (Derivation B Δ (unary cellTail childTy old)) :=
      outputTransport cellTail cod childTy ![old] rhs
        ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
    obtain ⟨together⟩ := cellEquation old binder childTy ⟨Derivation.conjunctionLeft cell⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ tail
    obtain ⟨eq⟩ := earlier.resultArrow
    simp only [goal,conjunctionRename,windowRename,eqnRelabel,rawConsRename,raw,namedRename]
    exact ⟨Derivation.conjunctionIntroduction bodyRun (trans eq together)⟩
  obtain ⟨both⟩ := report
  exact ⟨⟨Derivation.conjunctionLeft both⟩,⟨Derivation.conjunctionRight both⟩⟩

#print axioms exact_BoundLambdaReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundReplayProofV2
