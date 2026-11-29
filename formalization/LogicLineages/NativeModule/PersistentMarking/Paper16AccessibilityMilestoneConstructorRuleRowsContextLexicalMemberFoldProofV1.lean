module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseParsedFoldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseParsedFoldProof (ParsedFoldCases exact_OriginalSparseParsedFold)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (pairAt)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
  (exact_OpenLexicalArgsConsSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
  (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
  (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1 (exact_OpenScratchMemberCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberSyntaxProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem memberAtCons (P A : LexicalPrograms)
    (ctx key sc h t st headTy tailTys : OTerm α)
    (cell : D B Γ (consGraph sc h st)) (held : D B Γ (memberGraph sc key))
    (lower : D B Γ (memberCondition P A ctx key t st))
    (headReport : D B Γ (lexicalReport P ctx h headTy))
    (tailReport : D B Γ (lexicalReport A ctx t tailTys)) :
    D B Γ (lexicalPresent P ctx key) := by
  apply (exact_OpenScratchMemberCases B α Γ).2 sc h st key _ cell held
  · let eq := eqn h key
    have typed := addOne eq (lexicalPresentIntro P ctx h headTy headReport)
    have moved := moveLexicalPresent P ctx h key ⟨Derivation.hypothesis List.mem_cons_self⟩ typed
    exact moved.map Derivation.implicationIntroduction
  · let member := memberGraph st key
    obtain ⟨tail⟩ := addOne member (lexicalPresentIntro A ctx t tailTys tailReport)
    obtain ⟨ih⟩ := addOne member lower
    exact ⟨Derivation.implicationIntroduction (Derivation.implicationElimination
      (Derivation.implicationElimination ih (Derivation.hypothesis List.mem_cons_self)) tail)⟩

private theorem consProgress (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx key n sc h t st : OTerm α)
    (shape : D B Γ (eqn n (rawCons h t))) (cell : D B Γ (consGraph sc h st))
    (held : D B Γ (memberGraph sc key))
    (seen : D B Γ (lexicalPresent (typedArgsPrograms s F Decl DA R TV HV) ctx n))
    (lower : D B Γ (memberCondition (typedTermPrograms s F Decl DA R TV HV)
      (typedArgsPrograms s F Decl DA R TV HV) ctx key t st)) :
    D B Γ (lexicalPresent (typedTermPrograms s F Decl DA R TV HV) ctx key) := by
  let P := typedTermPrograms s F Decl DA R TV HV
  let A := typedArgsPrograms s F Decl DA R TV HV
  have raw := moveLexicalPresent A ctx n (rawCons h t) shape seen
  apply lexicalPresentCases A ctx (rawCons h t) (lexicalPresent P ctx key) raw
  intro β j Δ parentTy keep reported
  rw [rawConsRename] at reported
  rw [lexicalPresentRename]
  apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (h.relabel j) (t.relabel j) parentTy
    (lexicalPresent P (ctx.relabel j) (key.relabel j)) reported
  intro γ k Ω headTy tailTys stay _ typedHead typedTail
  let m := k ∘ j
  have keepBoth (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f mem)
  have cell' := renameInto cell m Ω keepBoth
  have member' := renameInto held m Ω keepBoth
  have earlier := renameInto lower m Ω keepBoth
  rw [consGraphRename] at cell'
  rw [graphRename] at member'
  rw [memberConditionRename] at earlier
  rw [lexicalPresentRename]
  have out := memberAtCons P A (ctx.relabel m) (key.relabel m) (sc.relabel m)
    (h.relabel m) (t.relabel m) (st.relabel m) headTy tailTys cell' member' earlier
    (by simpa only [m,Term.relabel_relabel] using typedHead)
    (by simpa only [m,Term.relabel_relabel] using typedTail)
  simpa only [m,Term.relabel_relabel] using out

private theorem memberFoldCases (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx key : OTerm α) :
    ParsedFoldCases B Γ (memberMotive (typedTermPrograms s F Decl DA R TV HV)
      (typedArgsPrograms s F Decl DA R TV HV) ctx key) := by
  let P := typedTermPrograms s F Decl DA R TV HV
  let A := typedArgsPrograms s F Decl DA R TV HV
  constructor
  · intro β j Δ n sc keep _ empty
    rw [memberMotiveAt]
    let member := memberGraph sc (key.relabel j)
    let present := lexicalPresent A (ctx.relabel j) n
    let Ω := present :: member :: Δ
    have found : D B Ω member := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have nil := addOne present (addOne member empty)
    obtain ⟨contradiction⟩ := (exact_OpenScratchMemberCases B β Ω).1 sc (key.relabel j) nil found
    exact ⟨Derivation.implicationIntroduction
      (Derivation.implicationIntroduction (Derivation.explosion contradiction))⟩
  · intro β j Δ n sc h t st keep _ _ raw _ _ scratch lower
    rw [memberMotiveAt] at lower ⊢
    let member := memberGraph sc (key.relabel j)
    let present := lexicalPresent A (ctx.relabel j) n
    let Ω := present :: member :: Δ
    have found : D B Ω member := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have typed : D B Ω present := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨out⟩ := consProgress s F Decl DA R TV HV (ctx.relabel j) (key.relabel j) n sc h t st
      (addOne present (addOne member raw)) (addOne present (addOne member scratch))
      found typed (addOne present (addOne member lower))
    exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction out)⟩

theorem exact_OpenLexicalArgsMember : OpenLexicalArgsMember := by
  intro s F Decl DA R TV HV B α Γ ctx key keyTy raw scratch argsTy P A parsed member source ann
  have run := exact_OriginalSparseParsedFold (memberMotive P A ctx key)
    (memberFoldCases s F Decl DA R TV HV ctx key) raw scratch parsed
  have body : D B Γ (memberCondition P A ctx key raw scratch) := by
    change D B Γ (pairAt (memberMotive P A ctx key) (fun i => .var ((id : α → α) i)) raw scratch) at run
    rw [memberMotiveAt P A ctx key id raw scratch] at run
    simpa only [Term.relabel_id] using run
  obtain ⟨keep⟩ := body
  obtain ⟨occurs⟩ := member
  obtain ⟨present⟩ := lexicalPresentIntro A ctx raw argsTy source
  have found : D B Γ (lexicalPresent P ctx key) :=
    ⟨Derivation.implicationElimination (Derivation.implicationElimination keep occurs) present⟩
  apply lexicalPresentCases P ctx key (lexicalReport P ctx key keyTy) found
  intro β j Δ seenTy retain report
  rw [lexicalReportRename]
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (ctx.relabel j) (key.relabel j) seenTy (lexicalReport P (ctx.relabel j) (key.relabel j) (keyTy.relabel j)) report
  intro γ k Ω context needs stay rows
  have both (f : Formula α) (mf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ω := by
    simpa only [formulaRelabelComposition] using stay _ (retain f mf)
  have original := renameInto ann (k ∘ j) Ω both
  simp only [unaryRename] at original
  have Ann : P.annotation = annType F Decl := rfl
  rw [lexicalReportRename]
  exact exact_OpenLexicalIntrinsicIntro B γ Ω P.syntaxGuard P.annotation P.admission P.requirements
    ((ctx.relabel j).relabel k) ((key.relabel j).relabel k) ((keyTy.relabel j).relabel k) context needs
    ⟨rows.1,rows.2.1,by simpa only [Ann,Term.relabel_relabel] using original,rows.2.2.2⟩

#print axioms exact_OpenLexicalArgsMember
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldProofV1
