module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardOrdinary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationHeadTerms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1 (exact_OpenLexicalOrdinaryRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1 (exact_OpenLexicalUnaryPairCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem ordinaryDeclared (F Decl : Program 1) (head args ty : OTerm α)
    (seen : D B Γ (unary (annType F Decl) ty (ordinaryKey head args))) :
    D B Γ (unary Decl ty head) := by
  apply programCases Decl ![head] _
  intro β j Δ out keep run
  rw [inputsRename] at run
  have given := renameInto seen j Δ keep
  simp only [unaryRename,ordinaryRename] at given
  let h := head.relabel j
  let a := args.relabel j
  let t := ty.relabel j
  have intrinsic := (exact_AnnotationHeadTerms F Decl B β Δ h out out a a).1 run
  have eq := valueUnique (annType F Decl) out t ![ordinaryKey h a] intrinsic given
  rw [unaryRename]
  exact outputTransport Decl out t ![h] eq run

set_option maxHeartbeats 780000 in
theorem exact_OpenLexicalTypedOrdinarySource : OpenLexicalTypedOrdinarySource := by
  intro s F Decl DA R TV HV B α Γ ctx head args ty goal P A source use
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply exact_OpenLexicalUnaryPairCases Args DA B α Γ args head goal
  intro β j Δ actual expected keep seenArgs seenDecl
  have old := renameInto source j Δ keep
  simp only [lexicalReportRename,ordinaryRename] at old
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (ctx.relabel j) (ordinaryKey (head.relabel j) (args.relabel j)) (ty.relabel j) (goal.relabel j) old
  intro γ k Ξ parsed need stay rows
  let m := k ∘ j
  let h := head.relabel m
  let a := args.relabel m
  let c := ctx.relabel m
  let t := ty.relabel m
  let l := actual.relabel k
  let e := expected.relabel k
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  have fields := renameInto seenArgs k Ξ stay
  have declared := renameInto seenDecl k Ξ stay
  simp only [unaryRename,Term.relabel_relabel] at fields declared
  have raw := rows.1
  have allowed := rows.2.1
  have own := rows.2.2.1
  have req := rows.2.2.2.1
  have parse := rows.2.2.2.2.1
  have holds := rows.2.2.2.2.2
  simp only [ordinaryRename,Term.relabel_relabel] at raw allowed own req
  simp only [Term.relabel_relabel] at parse holds
  have valid := (exact_GuardOrdinary Ann TV HV (constantOne 1) B γ Ξ h a).mp raw
  have live := (exact_GuardOrdinary Ann (conjunction TV T) (conjunction HV H) T B γ Ξ h a).mp allowed
  have joined := (exact_OpenLexicalOrdinaryRequirements R Ann Args DA B γ Ξ h a l e need fields declared).mp req
  have declaredResult := ordinaryDeclared F Decl h a t own
  have declaredFields := outputTransport DA e l ![h] ((andLeft joined).map symm) declared
  have child := exact_OpenLexicalIntrinsicIntro B γ Ξ A.syntaxGuard A.annotation A.admission A.requirements
    c a l parsed need ⟨andRight valid,andRight live,fields,andRight joined,parse,holds⟩
  rw [formulaRelabelComposition]
  exact use γ m Ξ l retain ⟨andLeft valid,andLeft live⟩ declaredResult declaredFields child

#print axioms exact_OpenLexicalTypedOrdinarySource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
