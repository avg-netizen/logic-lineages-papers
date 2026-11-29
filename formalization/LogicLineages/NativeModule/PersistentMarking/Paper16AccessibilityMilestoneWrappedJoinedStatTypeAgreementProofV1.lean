module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 0dd61abd3fda4a69962d91826e4ea9847fc7c7f6802a56b628c89a2e162b9f07. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationHeadTerms)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1 (statTypeWrap statTypeWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationProofV1 (exact_OpenStatWrappedAnnotation)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consTape (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem equalAt (F Decl : Program 1) (binders q r a b t u stored : OTerm α)
    (leftWrap : D B Γ (statLambdaWrapGraph q binders a))
    (rightWrap : D B Γ (statLambdaWrapGraph r binders b))
    (leftRead : D B Γ (unary (annType F Decl) t q))
    (rightRead : D B Γ (unary (annType F Decl) u r))
    (leftLeaf : D B Γ (unary (annType F Decl) stored a))
    (rightLeaf : D B Γ (unary (annType F Decl) stored b)) :
    D B Γ (eqn t u) := by
  let Ann := annType F Decl
  apply programCases statTypeWrap ![binders,stored] (eqn t u)
  intro β j Δ common keep read
  rw [binaryInputsRename] at read
  have arrows : D B Δ (statTypeWrapGraph common (binders.relabel j) (stored.relabel j)) := by
    simpa only [statTypeWrapGraph,statTypeWrap,recGraph,consTape] using read
  have qa := renameInto leftWrap j Δ keep
  have rb := renameInto rightWrap j Δ keep
  rw [statLambdaWrapRename] at qa rb
  have l := renameInto leftLeaf j Δ keep
  have h := renameInto rightLeaf j Δ keep
  have x := renameInto leftRead j Δ keep
  have y := renameInto rightRead j Δ keep
  simp only [exchangeImageUnaryRename] at l h x y
  have outerL := exact_OpenStatWrappedAnnotation F Decl B β Δ (binders.relabel j) (q.relabel j)
    common (a.relabel j) (stored.relabel j) qa arrows l
  have outerR := exact_OpenStatWrappedAnnotation F Decl B β Δ (binders.relabel j) (r.relabel j)
    common (b.relabel j) (stored.relabel j) rb arrows h
  obtain ⟨left⟩ := valueUnique Ann (t.relabel j) common ![q.relabel j] x outerL
  obtain ⟨right⟩ := valueUnique Ann common (u.relabel j) ![r.relabel j] outerR y
  rw [eqnRelabel]
  exact ⟨ID1Completion.InternalTagArithmeticSupportProof.trans left right⟩

set_option maxHeartbeats 840000 in
theorem exact_OpenStatTerminalTypeAgreement : OpenStatTerminalTypeAgreement := by
  intro F Decl B α Γ binders q r a b t u terminal leftWrap rightWrap leftRead rightRead
  let Ann := annType F Decl
  have agree (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst stored : OTerm β)
      (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
      (leftShape : D B Δ (eqn (a.relabel j) src))
      (rightShape : D B Δ (eqn (b.relabel j) dst))
      (leftType : D B Δ (unary Ann stored src))
      (rightType : D B Δ (unary Ann stored dst)) :
      D B Δ ((eqn t u).relabel j) := by
    have left := renameInto leftWrap j Δ keep
    have right := renameInto rightWrap j Δ keep
    rw [statLambdaWrapRename] at left right
    have l := renameInto leftRead j Δ keep
    have h := renameInto rightRead j Δ keep
    simp only [exchangeImageUnaryRename] at l h
    rw [eqnRelabel]
    exact equalAt F Decl (binders.relabel j) (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j)
      (t.relabel j) (u.relabel j) stored left right l h
      (exchangeImageUnaryTape Ann src (a.relabel j) stored (leftShape.map symm) leftType)
      (exchangeImageUnaryTape Ann dst (b.relabel j) stored (rightShape.map symm) rightType)
  apply exact_OpenStatTerminalAtoms Decl B α Γ a b (eqn t u) terminal
  · intro β j Δ head stored stamp bs keep leftShape rightShape declared
    have original := exact_AnnotationHeadTerms F Decl B β Δ head stored stamp bs z
    exact agree β j Δ (markInput head bs) (labelOutput head stored stamp bs z) stored keep
      leftShape rightShape (original.1 declared) original.2
  · intro β j Δ head stored low high bs es keep leftShape rightShape _
    have source := (exact_AnnotationHeadTerms F Decl B β Δ head stored high bs es).2
    have target := (exact_AnnotationHeadTerms F Decl B β Δ head stored low bs es).2
    exact agree β j Δ (labelOutput head stored high bs es) (labelOutput head stored low bs es) stored keep
      leftShape rightShape source target

#print axioms exact_OpenStatTerminalTypeAgreement

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementProofV1
