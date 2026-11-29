module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMembersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

/-! Frozen target SHA-256 8b728f08834e792f9e34ff44e061ffd6c35a7acb26bb838662f0ac690085f17f. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMembersProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (existsEmbeddedSubst liftTermSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenChecks (fromLeft fromRight)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1 (exact_ConstructorLexicalMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1 (memberType memberTypeBody)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1 (exact_ParsedPayloadMember)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatMembersTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem exact_PhysicalStatMembersFromBags : PhysicalStatMembersFromBags := by
  intro B α Γ base target kept removed added src dst ks rs ads left right reads bags
  refine ⟨?_,?_,?_⟩
  · intro q member
    exact ⟨exact_LiteralMemberReverse B α Γ src left q bags.sourcePermutation
      (fromLeft ks rs left q reads.leftAppend member),
      exact_LiteralMemberReverse B α Γ dst right q bags.targetPermutation
        (fromLeft ks ads right q reads.rightAppend member)⟩
  · intro q member
    exact exact_LiteralMemberReverse B α Γ src left q bags.sourcePermutation
      (fromRight ks rs left q reads.leftAppend member)
  · intro q member
    exact exact_LiteralMemberReverse B α Γ dst right q bags.targetPermutation
      (fromRight ks ads right q reads.rightAppend member)

private theorem lexicalSubst (P : LexicalPrograms) (ctx raw ty : OTerm α) (ts : α → OTerm β) :
    (lexicalReport P ctx raw ty).subst (fun a => emb (ts a)) =
      lexicalReport P (ctx.subst ts) (raw.subst ts) (ty.subst ts) := by
  simp only [lexicalReport,lexicalWindowReport,graph2,programSubst,consTermSubst,emptySubst,sucSubst]

private theorem memberTypeSubst (P : LexicalPrograms) (ctx member : OTerm α) (ts : α → OTerm β) :
    (memberType P ctx member).subst (fun a => emb (ts a)) =
      memberType P (ctx.subst ts) (member.subst ts) := by
  simp only [memberType,existsEmbeddedSubst,memberTypeBody,lexicalSubst,liftTermSubst] <;> rfl

private theorem memberTypeRename (P : LexicalPrograms) (ctx member : OTerm α) (j : α → β) :
    (memberType P ctx member).relabel j = memberType P (ctx.relabel j) (member.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (memberType P ctx member).subst (fun a => emb (.var (j a))) = _
  simp only [memberTypeSubst,← termRelabelAsSubst]

private theorem typedPhysicalMember (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx raw code types child : OTerm α)
    (parsed : D B Γ (unary parsedPayload code raw))
    (member : D B Γ (memberGraph code child))
    (list : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx raw types)) :
    D B Γ (memberType (typedTermPrograms s F Decl DA R TV HV) ctx child) := by
  apply exact_ParsedPayloadMember B α Γ raw code child _ parsed member
  intro β j Δ keep actual
  rw [memberTypeRename]
  have found := renameInto member j Δ keep
  rw [graphRename] at found
  have typed := renameInto list j Δ keep
  rw [lexicalReportRename] at typed
  exact exact_ConstructorLexicalMember s F Decl DA R TV HV B β Δ (ctx.relabel j) (child.relabel j)
    (raw.relabel j) (code.relabel j) (types.relabel j) (andI actual (andI found typed))

theorem exact_TypedStatMembersFromBags : TypedStatMembersFromBags := by
  intro s F Decl DA R TV HV Pl Pa B α Γ ctx base target kept removed added src dst ks rs ads left right
    sourceTypes targetTypes reads bags typedSrc typedDst
  have members := exact_PhysicalStatMembersFromBags B α Γ base target kept removed added src dst ks rs ads left right reads bags
  refine ⟨?_,?_,?_⟩
  · intro q m
    exact typedPhysicalMember s F Decl DA R TV HV ctx base src sourceTypes q reads.source (members.kept q m).1 typedSrc
  · intro q m
    exact typedPhysicalMember s F Decl DA R TV HV ctx base src sourceTypes q reads.source (members.removed q m) typedSrc
  · intro q m
    exact typedPhysicalMember s F Decl DA R TV HV ctx target dst targetTypes q reads.targetList (members.added q m) typedDst

#print axioms exact_PhysicalStatMembersFromBags
#print axioms exact_TypedStatMembersFromBags

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMembersProofV1
