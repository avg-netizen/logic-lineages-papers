module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! Frozen target SHA-256 f91fe018509fa0a8a34966167210a2783db448b89174768573981ea2d3f555ac. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTypeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
  (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
  (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR andI)

attribute [local irreducible] programGraph

set_option maxHeartbeats 750000 in
theorem exact_OpenStatImageHeadType : OpenStatImageHeadType := by
  intro S K F Decl DA R TV HV fallback s P T base V Va baseM C Q headers B α Γ
    ctx ty left right f stored stamp bs es g args leftQ rightQ leftShape rightShape
  let a := labelOutput f stored (suc stamp) bs es
  let b := markInput g args
  let Ls := literalMember s.window.2
  let typedHeaders := exact_UnitAuxSyntaxHeaders V TV headers
  let lex := exact_CoherentWindowErasure s F Decl DA R HV V TV baseM
    (lexicalFormer s F Decl DA R TV HV) typedHeaders B α Γ
  have leftLiteral := inputsTransport Q (suc z) ![ctx,ty,left] ![ctx,ty,a]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases leftShape (fun k => Fin.elim0 k))) i) leftQ
  have rightLiteral := inputsTransport Q (suc z) ![ctx,ty,right] ![ctx,ty,b]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases rightShape (fun k => Fin.elim0 k))) i) rightQ
  let firstGoal := eqn ty stored ⊓ unary Ls (suc z) f
  have first : D B Γ firstGoal := by
    apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ
      ctx f stored (suc stamp) bs es ty firstGoal (lex ctx ty a leftLiteral)
    intro β j Δ domains extraTypes keep reported head _ _ _ _
    simp only [firstGoal,conjunctionRename,eqnRelabel,unaryRename,sucRelabel,zRelabel]
    exact andI reported (andR (conjunctionRecover HV Ls ![f.relabel j] head.2))
  let secondGoal := unary Ls (suc z) g ⊓ unary Decl ty g
  have second : D B Γ secondGoal := by
    apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ ctx g args ty secondGoal
      (lex ctx ty b rightLiteral)
    intro β j Δ fieldTypes keep head declared _ _
    simp only [secondGoal,conjunctionRename,unaryRename,sucRelabel,zRelabel]
    exact andI (andR (conjunctionRecover HV Ls ![g.relabel j] head.2)) declared
  have declaration : D B Γ (unary Decl stored g) :=
    outputTransport Decl ty stored ![g] (andL first) (andR second)
  obtain ⟨leftStrict,leftCovered⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty left).mp leftQ
  obtain ⟨rightStrict,rightCovered⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty right).mp rightQ
  have leftSyntax := andR (exact_OpenCoveredMemoObservations C s base T Va ctx ty left leftCovered)
  have rightSyntax := andR (exact_OpenCoveredMemoObservations C s base T Va ctx ty right rightCovered)
  exact ⟨⟨leftSyntax,rightSyntax,leftCovered,rightCovered,leftStrict,rightStrict⟩,
    andR first,andL second,declaration⟩

#print axioms exact_OpenStatImageHeadType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageHeadTypeProofV1
