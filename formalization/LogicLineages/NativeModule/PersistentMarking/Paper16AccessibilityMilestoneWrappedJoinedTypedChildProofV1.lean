module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawClassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeAnnotationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedGrammarTypeInclusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
  (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1 (exact_FixedHeadResultGrammar)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleRawClassProofV1 (exact_OpenLexicalRawClassAttach)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
  (exact_OpenLexicalMeasuredRawReports)
open Paper16AccessibilityMilestoneSharedExchangeAnnotationProofV1 (exact_OpenLexicalExchangeTypeAgree)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (imageSyntax)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeColumnGuards)
open Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1 (exact_FilteredMemoLeastPreserves)
open Paper16AccessibilityMilestoneWrappedJoinedChildStableProofV1
  (exact_CoherentLexicalWindowTypeUnique exact_ChildAddressRespectsTypedMemoEdge)
open Paper16AccessibilityMilestoneWrappedJoinedTypedChildTargetsV1

attribute [local irreducible] programGraph

private theorem lexicalSyntax {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Pl : LexicalPrograms) (ctx raw ty : OTerm α) (held : D B Γ (lexicalReport Pl ctx raw ty)) :
    D B Γ (unary Pl.syntaxGuard (suc z) raw) := by
  apply exact_OpenLexicalIntrinsicCases B α Γ Pl.syntaxGuard Pl.annotation Pl.admission Pl.requirements
    ctx raw ty _ held
  intro β j Δ _ _ _ reports
  rw [exchangeImageUnaryRename,sucRelabel,zRelabel]
  exact reports.1

set_option maxHeartbeats 650000 in
theorem exact_CommonLexicalChildAddressTransfer : CommonLexicalChildAddressTransfer := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va bound Pex X baseM C Q Base L
    decl headers B α Γ ctx a b t u address _ typedA typedB forward reverse seen
  have leftSyntax := lexicalSyntax Pl ctx a t typedA
  have rightSyntax := lexicalSyntax Pl ctx b u typedB
  have ab : G B Γ X (suc z) ![a,b] :=
    (exact_OpenExchangeColumnGuards true (imageSyntax Pex true) Pex.head Pex.declaration
      rawExchangeBag B α Γ a b).mpr ⟨leftSyntax,rightSyntax,forward⟩
  have ba : G B Γ X (suc z) ![b,a] :=
    (exact_OpenExchangeColumnGuards true (imageSyntax Pex true) Pex.head Pex.declaration
      rawExchangeBag B α Γ b a).mpr ⟨rightSyntax,leftSyntax,reverse⟩
  have equal := exact_OpenLexicalExchangeTypeAgree s F Decl DA R TV HV bound B α Γ ctx a b t u
    ab typedA typedB
  have read := exact_OpenLexicalMeasuredRawReports s (exact_FixedGrammarTypeInclusion S K)
    F Decl DA R TV HV fallback (exact_FixedHeadResultGrammar S K Decl decl) B α Γ ctx
  have winA : D B Γ (windowAt Q ctx t a) := (read t a typedA).1
  have winB : D B Γ (windowAt Q ctx t b) :=
    inputsTransport Q (suc z) ![ctx,u,b] ![ctx,t,b]
      (fun i => Fin.cases ⟨refl _⟩ (Fin.cases (equal.map symm) (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) i)
      (read u b typedB).1
  have arc := exact_OpenLexicalRawClassAttach S K F Decl DA R TV HV fallback decl headers
    B α Γ ctx t a b ab ba winA winB
  have unique := exact_CoherentLexicalWindowTypeUnique s F Decl DA R TV HV baseM (exact_UnitAuxSyntaxHeaders V TV headers)
  obtain ⟨back,_,stable,reports⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have filtered := exact_FilteredMemoLeastPreserves C Base s back stable reports
  exact exact_ChildAddressRespectsTypedMemoEdge Q L (recursiveTypedMemo Base) unique filtered _
    B α Γ ctx t a b address winA winB arc seen

#print axioms exact_CommonLexicalChildAddressTransfer

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypedChildProofV1
