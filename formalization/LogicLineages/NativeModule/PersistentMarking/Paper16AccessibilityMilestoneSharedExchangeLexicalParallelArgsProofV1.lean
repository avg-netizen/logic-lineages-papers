module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeParallelListProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `7ee18a90b0f0cdba75e60f0568ea174cad5ba130ed9a4e7e5a85f25599cef4ad`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (strictTransport)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds exact_OpenSparsePairStrict)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1 (exact_OpenLexicalArgsConsSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalIntrinsicBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeParallelListProofV1 (exact_OpenParallelConsView exact_OpenParallelNilExclusion)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
  (exchangeImageUnaryRename exchangeImageGraphRename exchangeImagePairTape exchangeImagePairEqual)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveRaw (P : LexicalPrograms) (ctx left right ty : OTerm α)
    (same : D B Γ (eqn left right)) (held : D B Γ (lexicalReport P ctx left ty)) :
    D B Γ (lexicalReport P ctx right ty) := by
  let M := lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements
  exact exchangeImagePairTape M ctx left ctx right (suc ty) ⟨refl ctx⟩ same held

private theorem syntaxAt (P : LexicalPrograms) (ctx raw ty : OTerm α)
    (held : D B Γ (lexicalReport P ctx raw ty)) :
    D B Γ (unary P.syntaxGuard (suc z) raw) := by
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
    ctx raw ty _ held
  intro β j Δ _ _ _ reports
  rw [exchangeImageUnaryRename,sucRelabel,zRelabel]
  exact reports.1

private theorem argsCases (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx raw ty : OTerm α) (goal : Formula α)
    (held : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx raw ty))
    (nil : D B (eqn raw z :: Γ) goal)
    (cons : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head tail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (raw.relabel j) (rawCons head tail)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  have actual := syntaxAt (typedArgsPrograms s F Decl DA R TV HV) ctx raw ty held
  apply exact_GuardArgumentCases (annType F Decl) TV HV (constantOne 1) B α Γ raw goal actual nil
  intro β j Δ head tail keep shape _
  exact cons β j Δ head tail keep shape

private theorem relationTape (Raw : Program 2) (left right a b : OTerm α)
    (eqA : D B Γ (eqn left a)) (eqB : D B Γ (eqn right b))
    (related : D B Γ (imageRelation (parallelRelation Raw) false left right)) :
    D B Γ (imageRelation (parallelRelation Raw) false a b) :=
  exchangeImagePairTape (parallelRelation Raw false) left right a b (suc z) eqA eqB related

private theorem readCons (s : Settings) (F Decl DA R TV HV : Program 1) (Raw : Program 2)
    (ctx left right lt rt a l b r : OTerm α) (goal : Formula α) :
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport A ctx left lt) → D B Γ (lexicalReport A ctx right rt) →
    D B Γ (eqn left (rawCons a l)) → D B Γ (eqn right (rawCons b r)) →
    D B Γ (imageRelation (parallelRelation Raw) false left right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (atype ltypes btype rtypes : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      LexicalParallelConsRows P A Raw B Δ (ctx.relabel j) (left.relabel j) (right.relabel j)
        (lt.relabel j) (rt.relabel j) (a.relabel j) (l.relabel j) (b.relabel j) (r.relabel j)
        atype ltypes btype rtypes →
      D B Δ (goal.relabel j)) → D B Γ goal := by
  intro P A leftAt rightAt leftShape rightShape related use
  let listA := rawCons a l
  let listB := rawCons b r
  have originalLeft := moveRaw A ctx left listA lt leftShape leftAt
  have originalRight := moveRaw A ctx right listB rt rightShape rightAt
  have relatedChildren := (exact_OpenParallelConsView Raw B α Γ a b l r).mp
    (relationTape Raw left right listA listB leftShape rightShape related)
  have key := exchangeImagePairEqual left right listA listB leftShape rightShape
  have first := exact_OpenRawConsBounds B α Γ a l
  have last := exact_OpenRawConsBounds B α Γ b r
  have headRank := strictTransport (pairTerm a b) (pairTerm left right) (pairTerm a b)
    (pairTerm listA listB) ⟨refl _⟩ key (exact_OpenSparsePairStrict B α Γ a b listA listB first.1 last.1)
  have tailRank := strictTransport (pairTerm l r) (pairTerm left right) (pairTerm l r)
    (pairTerm listA listB) ⟨refl _⟩ key (exact_OpenSparsePairStrict B α Γ l r listA listB first.2 last.2)
  apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B α Γ ctx a l lt goal originalLeft
  intro β j Δ atype ltypes keep typesA headA tailA
  have next := renameInto originalRight j Δ keep
  simp only [lexicalReportRename,rawConsRename,listB] at next
  apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B β Δ
    (ctx.relabel j) (b.relabel j) (r.relabel j) (rt.relabel j) (goal.relabel j) next
  intro γ k Θ btype rtypes stay typesB headB tailB
  let m := k ∘ j
  let holds := keepsComp Γ Δ Θ j k keep stay
  have leftEq := renameInto leftShape m Θ holds
  have rightEq := renameInto rightShape m Θ holds
  simp only [eqnRelabel,rawConsRename] at leftEq rightEq
  have annotationA := renameInto typesA k Θ stay
  simp only [eqnRelabel,rawConsRename,Term.relabel_relabel] at annotationA
  simp only [Term.relabel_relabel] at typesB
  have typedHead := renameInto headA k Θ stay
  have typedTail := renameInto tailA k Θ stay
  simp only [lexicalReportRename,Term.relabel_relabel] at typedHead typedTail
  simp only [Term.relabel_relabel] at headB tailB
  have headR := renameInto (andL relatedChildren) m Θ holds
  have tailR := renameInto (andR relatedChildren) m Θ holds
  simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at headR tailR
  have headSmall := renameInto headRank m Θ holds
  have tailSmall := renameInto tailRank m Θ holds
  simp only [orderRename,typedPairRename] at headSmall tailSmall
  rw [formulaRelabelComposition]
  exact use γ m Θ (atype.relabel k) (ltypes.relabel k) btype rtypes holds
    ⟨leftEq,rightEq,annotationA,typesB,typedHead,headB,typedTail,tailB,headR,tailR,headSmall,tailSmall⟩

set_option maxHeartbeats 1000000 in
theorem exact_OpenLexicalParallelArgs : OpenLexicalParallelArgs := by
  intro s F Decl DA R TV HV Raw B α Γ ctx left right lt rt goal P A leftAt rightAt related nilCases consCases
  apply argsCases s F Decl DA R TV HV ctx left lt goal leftAt
  · let Z := eqn left z
    let Δ := Z :: Γ
    have leftNil : D B Δ Z := hyp
    have typedRight : D B Δ (lexicalReport A ctx right rt) := wk rightAt
    have linked : D B Δ (imageRelation (parallelRelation Raw) false left right) := wk related
    apply argsCases s F Decl DA R TV HV ctx right rt goal typedRight
    · let W := eqn right z
      let Θ := W :: Δ
      have first : D B Θ (eqn (left.relabel id) z) := by
        simpa only [Term.relabel_id,Z] using (show D B Θ Z from wk leftNil)
      have last : D B Θ (eqn (right.relabel id) z) := by
        simpa only [Term.relabel_id,W] using (show D B Θ W from hyp)
      have keep : ∀ f ∈ Γ, f.relabel id ∈ Θ := by
        intro f h
        simpa only [renameIdentity] using List.mem_cons_of_mem W (List.mem_cons_of_mem Z h)
      simpa only [renameIdentity] using nilCases α id Θ keep first last
    · intro β j Θ b r keep rightShape
      have first := renameInto leftNil j Θ keep
      simp only [Z,eqnRelabel,zRelabel] at first
      have old := renameInto linked j Θ keep
      simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at old
      have mixed := relationTape Raw (left.relabel j) (right.relabel j) z (rawCons b r) first rightShape old
      exact ((exact_OpenParallelNilExclusion Raw B β Θ b r).1 mixed).map Derivation.explosion
  · intro β j Δ a l keep leftShape
    have typedRight := renameInto rightAt j Δ keep
    rw [lexicalReportRename] at typedRight
    apply argsCases s F Decl DA R TV HV (ctx.relabel j) (right.relabel j) (rt.relabel j)
      (goal.relabel j) typedRight
    · let W := eqn (right.relabel j) z
      let Θ := W :: Δ
      have keep' : ∀ f ∈ Γ, f.relabel j ∈ Θ :=
        fun f h => List.mem_cons_of_mem W (keep f h)
      have first : D B Θ (eqn (left.relabel j) (rawCons a l)) := wk leftShape
      have last : D B Θ (eqn (right.relabel j) z) := hyp
      have old := renameInto related j Θ keep'
      simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at old
      have mixed := relationTape Raw (left.relabel j) (right.relabel j) (rawCons a l) z first last old
      exact ((exact_OpenParallelNilExclusion Raw B β Θ a l).2 mixed).map Derivation.explosion
    · intro γ k Θ b r stay rightShape
      let m := k ∘ j
      let holds := keepsComp Γ Δ Θ j k keep stay
      let a' := a.relabel k
      let l' := l.relabel k
      let x := left.relabel m
      let y := right.relabel m
      let c := ctx.relabel m
      let t := lt.relabel m
      let u := rt.relabel m
      have leftEq := renameInto leftShape k Θ stay
      simp only [eqnRelabel,rawConsRename,Term.relabel_relabel] at leftEq
      have rightEq : D B Θ (eqn y (rawCons b r)) := by
        simpa only [y,m,Term.relabel_relabel] using rightShape
      have leftRun := renameInto leftAt m Θ holds
      have rightRun := renameInto rightAt m Θ holds
      simp only [lexicalReportRename] at leftRun rightRun
      have old := renameInto related m Θ holds
      simp only [imageRelation,exchangeImageGraphRename,sucRelabel,zRelabel] at old
      rw [formulaRelabelComposition]
      apply readCons s F Decl DA R TV HV Raw c x y t u a' l' b r (goal.relabel m)
        leftRun rightRun leftEq rightEq old
      intro δ q Ω atype ltypes btype rtypes retain rows
      let n := q ∘ m
      let safe := keepsComp Γ Θ Ω m q holds retain
      have preserved : LexicalParallelConsRows P A Raw B Ω (ctx.relabel n)
          (left.relabel n) (right.relabel n) (lt.relabel n) (rt.relabel n)
          (a'.relabel q) (l'.relabel q) (b.relabel q) (r.relabel q) atype ltypes btype rtypes := by
        simpa only [c,x,y,t,u,n,Term.relabel_relabel] using rows
      rw [formulaRelabelComposition]
      exact consCases δ n Ω (a'.relabel q) (l'.relabel q) (b.relabel q) (r.relabel q)
        atype ltypes btype rtypes safe preserved

#print axioms exact_OpenLexicalParallelArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalParallelArgsProofV1
