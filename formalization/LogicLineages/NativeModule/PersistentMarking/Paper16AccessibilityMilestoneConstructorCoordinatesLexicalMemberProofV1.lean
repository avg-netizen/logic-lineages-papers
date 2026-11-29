module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Frozen target SHA-256 `fed904814c3a4591ac3711359d38e8e220035d2820f99bd7c672c4fe17a35f28`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (existsEmbeddedSubst liftTermSubst)
open ID1Completion.InternalControlGraphSupportProof (programRename headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn eqnRelabel suc sucRelabel z sucSubst bindEmbedding liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (memberSubst)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
  (exact_OpenLexicalArgsConsSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
  (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1
  (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2 (exact_SparseParsedCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1 (exact_ScratchMemberConsCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp wk impI mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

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

private theorem parserSubst (out raw : OTerm α) (ts : α → OTerm β) :
    (parserGraph out raw).subst (fun a => emb (ts a)) =
      parserGraph (out.subst ts) (raw.subst ts) := by
  unfold parserGraph
  rw [programSubst]
  congr 1
  funext i
  obtain rfl := Fin.eq_zero i
  rfl

private theorem rowSubst (P A : LexicalPrograms) (ctx member raw scratch types : OTerm α)
    (ts : α → OTerm β) :
    (memberRow P A ctx member raw scratch types).subst (fun a => emb (ts a)) =
      memberRow P A (ctx.subst ts) (member.subst ts) (raw.subst ts)
        (scratch.subst ts) (types.subst ts) := by
  simp only [memberRow,listReports,impSubst,conjunctionSubst,parserSubst,sucSubst,
    memberSubst,lexicalSubst,memberTypeSubst]

private theorem atSubst (P A : LexicalPrograms) (ctx member raw : OTerm α) (ts : α → OTerm β) :
    (membersAt P A ctx member raw).subst (fun a => emb (ts a)) =
      membersAt P A (ctx.subst ts) (member.subst ts) (raw.subst ts) := by
  unfold membersAt memberMatrix
  rw [allBlockSubst,liftedEmbedding,rowSubst]
  simp only [liftSubst,Term.subst,Sum.elim_inr]

private theorem atRename (P A : LexicalPrograms) (ctx member raw : OTerm α) (j : α → β) :
    (membersAt P A ctx member raw).relabel j =
      membersAt P A (ctx.relabel j) (member.relabel j) (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (membersAt P A ctx member raw).subst (fun a => emb (.var (j a))) = _
  simp only [atSubst,← termRelabelAsSubst]

private theorem belowMemberRename (P A : LexicalPrograms) (ctx member raw : OTerm α) (j : α → β) :
    (below (memberMotive P A ctx member) raw).relabel j =
      below (memberMotive P A (ctx.relabel j) (member.relabel j)) (raw.relabel j) := by
  rw [belowRename]
  unfold memberMotive
  rw [atRename]
  simp only [Term.relabel_relabel] <;> rfl

private theorem motiveInstantiate (P A : LexicalPrograms) (ctx member raw : OTerm α) :
    instantiate (memberMotive P A ctx member) (emb raw) = membersAt P A ctx member raw := by
  rw [memberMotive,instantiate,bindEmbedding,atSubst]
  simp only [liftBind,varBind]

private theorem liftMotive (P A : LexicalPrograms) (ctx member : OTerm α) :
    lift (memberMotive P A ctx member) =
      memberMotive P A (ctx.relabel Sum.inl) (member.relabel Sum.inl) := by
  unfold lift memberMotive
  rw [atRename]
  simp only [Term.relabel_relabel] <;> rfl

private theorem earlierAt (P A : LexicalPrograms) (ctx member raw child : OTerm α)
    (lower : D B Γ (ltF child raw))
    (before : D B Γ (below (memberMotive P A ctx member) raw)) :
    D B Γ (membersAt P A ctx member child) := by
  obtain ⟨all⟩ := before
  obtain ⟨smaller⟩ := lower
  have point := Derivation.universalElimination (emb child) all
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (memberMotive P A ctx member))
    (emb child)) at point
  rw [belowElimSyntax,motiveInstantiate] at point
  exact ⟨Derivation.implicationElimination point smaller⟩

private theorem useAt (P A : LexicalPrograms) (ctx member raw scratch types : OTerm α)
    (held : D B Γ (membersAt P A ctx member raw))
    (reports : D B Γ (listReports A ctx member raw scratch types)) :
    D B Γ (memberType P ctx member) := by
  let values : Fin 2 → OTerm α := ![scratch,types]
  have row := elimination B α 2 Γ (memberMatrix P A ctx member raw) (fun i => emb (values i)) held
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (values i)) =
      fun a => emb (Sum.elim FirstOrder.Language.Term.var values a) := by
    funext a
    cases a <;> rfl
  rw [tape] at row
  simp only [memberMatrix,rowSubst,witnessLift,Term.subst,Sum.elim_inr] at row
  exact mp row reports

private theorem memberIntro (P : LexicalPrograms) (ctx member ty : OTerm α)
    (held : D B Γ (lexicalReport P ctx member ty)) : D B Γ (memberType P ctx member) := by
  obtain ⟨actual⟩ := held
  refine ⟨Derivation.existentialIntroduction (emb ty) ?_⟩
  rw [instantiate,bindEmbedding,memberTypeBody,lexicalSubst]
  simp only [liftBind,varBind]
  exact actual

private theorem moveLexical (P : LexicalPrograms) (ctx raw other ty : OTerm α)
    (equal : D B Γ (eqn raw other)) (typed : D B Γ (lexicalReport P ctx raw ty)) :
    D B Γ (lexicalReport P ctx other ty) := by
  unfold lexicalReport lexicalWindowReport graph2 programGraph at typed ⊢
  apply graphInputTransport B α 2 Γ _ (suc ty) ![ctx,raw] ![ctx,other] _ typed
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl ctx⟩ (Fin.cases equal fun j => Fin.elim0 j) i

private theorem memberStep (s : NumberedWindowScalarAlgorithm.Settings)
    (F Decl DA R TV HV : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 1)
    (ctx member raw : OTerm α) :
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (below (memberMotive P A ctx member) raw) → D B Γ (membersAt P A ctx member raw) := by
  intro P A before
  apply introduction B α 2 Γ (memberMatrix P A ctx member raw)
  let j : α → α ⊕ Fin 2 := Sum.inl
  let c := ctx.relabel j
  let a := member.relabel j
  let r := raw.relabel j
  let scratch : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let types : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let own := listReports A c a r scratch types
  let Δ := own :: Γ.map (fun f => f.relabel j)
  have keep (f : Formula α) (h : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  have reports : D B Δ own := hyp
  have parsed := andL reports
  have found := andL (andR reports)
  have typed := andR (andR reports)
  have prior := renameInto before j Δ keep
  rw [belowMemberRename] at prior
  change D B (Γ.map (fun f => f.relabel j)) (own.imp (memberType P c a))
  apply impI
  apply exact_SparseParsedCases B (α ⊕ Fin 2) Δ r scratch (memberType P c a) parsed
  · intro Ω retain _ isNil
    have mem := found.map (Derivation.weakening retain)
    have impossible : D B Ω (memberGraph z a) := headTransport scratchMember (suc z) scratch z ![a] isNil mem
    obtain ⟨bad⟩ := exact_NoScratchNilMember a impossible
    exact ⟨Derivation.explosion bad⟩
  · intro γ k Ω head tail rest retain shape smaller tailParsed cell
    rw [memberTypeRename]
    let C := c.relabel k
    let A₀ := a.relabel k
    let X := r.relabel k
    let T := types.relabel k
    have src := renameInto typed k Ω retain
    rw [lexicalReportRename] at src
    have mem := renameInto found k Ω retain
    rw [graphRename] at mem
    have earlier := renameInto prior k Ω retain
    rw [belowMemberRename] at earlier
    have headList := moveLexical A C X (rawCons head tail) T shape src
    apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B γ Ω C head tail T
      (memberType P C A₀) headList
    intro δ l Ξ headTy tailTys retain' _ typedHead typedTail
    rw [memberTypeRename]
    have old := renameInto mem l Ξ retain'
    rw [graphRename] at old
    have splitCell := renameInto cell l Ξ retain'
    rw [consGraphRename] at splitCell
    have split := exact_ScratchMemberConsCases B δ Ξ _ (head.relabel l) (rest.relabel l)
      (A₀.relabel l) splitCell old
    apply stationaryCases split
    · have same : D B (eqn (head.relabel l) (A₀.relabel l) :: Ξ)
          (eqn (head.relabel l) (A₀.relabel l)) := hyp
      exact memberIntro P (C.relabel l) (A₀.relabel l) headTy
        (moveLexical P (C.relabel l) (head.relabel l) (A₀.relabel l) headTy same (wk typedHead))
    · have memberTail : D B (memberGraph (rest.relabel l) (A₀.relabel l) :: Ξ)
          (memberGraph (rest.relabel l) (A₀.relabel l)) := hyp
      have lower := renameInto smaller l Ξ retain'
      rw [orderRename] at lower
      have previous := renameInto earlier l Ξ retain'
      rw [belowMemberRename] at previous
      have tailRead := renameInto tailParsed l Ξ retain'
      simp only [parserGraph,programRename,unaryInputsRename,sucRelabel] at tailRead
      have ih := earlierAt P A (C.relabel l) (A₀.relabel l) (X.relabel l) (tail.relabel l)
        lower previous
      exact useAt P A (C.relabel l) (A₀.relabel l) (tail.relabel l) (rest.relabel l) tailTys
        (wk ih) (andI (wk tailRead) (andI memberTail (wk typedTail)))

set_option maxHeartbeats 1000000 in
theorem exact_ConstructorLexicalMember : ConstructorLexicalMember := by
  intro s F Decl DA R TV HV B α Γ ctx member raw scratch types P A reports
  let θ := memberMotive P A ctx member
  have step : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B (below (lift (memberMotive P A ctx member)) (.var (.inr 0)) :: Γ.map weaken)
      (membersAt P A (ctx.relabel Sum.inl) (member.relabel Sum.inl) (.var (.inr 0)))
    rw [liftMotive]
    exact memberStep s F Decl DA R TV HV (ctx.relabel Sum.inl) (member.relabel Sum.inl)
      (.var (.inr 0)) hyp
  obtain ⟨all⟩ := strongInduction θ step
  have result := Derivation.universalElimination (emb raw) all
  change Derivation B Γ (instantiate (memberMotive P A ctx member) (emb raw)) at result
  rw [motiveInstantiate] at result
  exact useAt P A ctx member raw scratch types ⟨result⟩ reports

#print axioms exact_ConstructorLexicalMember

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalMemberProofV1
