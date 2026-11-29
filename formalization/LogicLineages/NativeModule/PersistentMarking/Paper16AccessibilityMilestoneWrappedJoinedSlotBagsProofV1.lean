module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotBagsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFoldBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralEquivalenceReflexive)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
  (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadReadProofV1 (exact_GuardedArgsParserPresent)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralArgsSyntax)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1 (exact_OpenRawExchangeBagCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (exchangeProjection)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp mp)
open Paper16AccessibilityMilestoneWrappedJoinedFoldBagsProofV1 (exact_SharedConstructorBagsFromAddressFold)
open Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldProofV1 (exact_OpenLexicalExchangeAddressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedLexicalFoldTargetsV1 (LexicalChildAddressTransfer)
open Paper16AccessibilityMilestoneWrappedJoinedPermutedBagsProofV1 (exact_SharedConstructorBagsFromSlotPermutation)
open Paper16AccessibilityMilestoneWrappedJoinedSlotExchangeTargetsV1 (slotExchange)
open Paper16AccessibilityMilestoneWrappedJoinedSlotBagsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepComp {β γ : Type} {Δ : List (Formula β)} {Θ : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (stay : ∀ p ∈ Δ, p.relabel k ∈ Θ) : ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Θ := by
  intro p hp
  simpa only [formulaRelabelComposition] using stay _ (keep p hp)

private theorem parserRename {β : Type} (parsed raw : OTerm α) (j : α → β) :
    (parserGraph parsed raw).relabel j = parserGraph (parsed.relabel j) (raw.relabel j) := by
  simp only [parserGraph,programRename,inputsRename]

private theorem actualPayload (raw scratch : OTerm α) (held : D B Γ (parserGraph (suc scratch) raw)) :
    D B Γ (unary parsedPayload scratch raw) := by
  apply compositionValue predecessor (Fin.cons parser Fin.elim0) scratch ![raw]
    (Fin.cons (suc scratch) Fin.elim0) (predecessorSuccessor scratch)
  intro i
  obtain rfl := Fin.eq_zero i
  exact held

private theorem readerTyping (s : Settings) (F Decl DA R TV HV : Program 1) (ctx raw ty : OTerm α)
    (goal : Formula α) (typed : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx raw ty))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (scratch : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (parserGraph (suc scratch) (raw.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let A := typedArgsPrograms s F Decl DA R TV HV
  apply exact_OpenLexicalIntrinsicCases B α Γ A.syntaxGuard A.annotation A.admission A.requirements
    ctx raw ty goal typed
  intro β j Δ _ _ keep rows
  have valid : D B Δ (unary (structuralArgsSyntax (annType F Decl) TV HV) (suc z) (raw.relabel j)) := rows.1
  have no := exact_GuardedArgsParserPresent (annType F Decl) TV HV (constantOne 1) B β Δ (raw.relabel j) valid
  apply optionGraphCases parser ![raw.relabel j] (goal.relabel j)
  · intro γ k Θ stay absent
    rw [inputsRename] at absent
    have rejected := renameInto no k Θ stay
    change D B Θ (((parserGraph z (raw.relabel j)).relabel k).not) at rejected
    rw [parserRename,zRelabel] at rejected
    exact (mp rejected absent).map Derivation.explosion
  · intro γ k Θ scratch stay parsed
    rw [inputsRename] at parsed
    rw [formulaRelabelComposition]
    exact use γ (k ∘ j) Θ scratch (keepComp keep stay)
      (by simpa only [parserGraph,Term.relabel_relabel] using parsed)

private theorem finishRead {β : Type} {Δ : List (Formula β)}
    (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool) (x y : OTerm α) (goal : Formula α)
    (j : α → β) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (use : SharedSlotBags B Γ i G types extras x y goal) :
    SharedSlotBags B Δ i G types extras (x.relabel j) (y.relabel j) (goal.relabel j) := by
  intro γ k Θ scratch bag stay xl yl xb yb
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Θ scratch bag (keepComp keep stay)
    (by simpa only [Term.relabel_relabel] using xl)
    (by simpa only [Term.relabel_relabel] using yl)
    (by simpa only [Term.relabel_relabel] using xb)
    (by simpa only [Term.relabel_relabel] using yb)

theorem exact_OpenEqualConstructorSlotBags : OpenEqualConstructorSlotBags := by
  intro i G types extras B α Γ x y ctx a b goal read ctxX ctxY slotX slotY same use
  apply programCases parsedPayload ![a] goal
  intro β j Δ decoded keep parsed
  rw [inputsRename] at parsed
  have shared := renameInto same j Δ keep
  rw [eqnRelabel] at shared
  exact exact_SharedConstructorBagsFromSlotPermutation i G types extras B β Δ
    (x.relabel j) (y.relabel j) (ctx.relabel j) (a.relabel j) (b.relabel j) decoded decoded (goal.relabel j)
    (moveReport j Δ keep rawContext ctx x ctxX) (moveReport j Δ keep rawContext ctx y ctxY)
    (moveReport j Δ keep read a x slotX) (moveReport j Δ keep read b y slotY)
    parsed (exchangeImageUnaryTape parsedPayload (a.relabel j) (b.relabel j) decoded shared parsed)
    (exact_LiteralEquivalenceReflexive B β Δ decoded)
    (finishRead i G types extras x y goal j keep use)

private theorem bagBranch (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (x y ctx a b : OTerm α) (goal : Formula α)
    (ctxX : D B Γ (unary rawContext ctx x)) (ctxY : D B Γ (unary rawContext ctx y))
    (slotX : D B Γ (unary (if extras then extraSlots else baseSlots) a x))
    (slotY : D B Γ (unary (if extras then extraSlots else baseSlots) b y))
    (bag : D B Γ (programGraph rawExchangeBag (suc z) ![a,b]))
    (use : SharedSlotBags B Γ i G types extras x y goal) : D B Γ goal := by
  let read := if extras then extraSlots else baseSlots
  apply exact_OpenRawExchangeBagCases B α Γ a b goal bag
  intro β j Δ u v keep parsedX parsedY perm
  exact exact_SharedConstructorBagsFromSlotPermutation i G types extras B β Δ
    (x.relabel j) (y.relabel j) (ctx.relabel j) (a.relabel j) (b.relabel j) u v (goal.relabel j)
    (moveReport j Δ keep rawContext ctx x ctxX) (moveReport j Δ keep rawContext ctx y ctxY)
    (moveReport j Δ keep read a x slotX) (moveReport j Δ keep read b y slotY)
    (actualPayload (a.relabel j) u parsedX) (actualPayload (b.relabel j) v parsedY) perm
    (finishRead i G types extras x y goal j keep use)

private theorem recursiveBranch (s : Settings) (F Decl DA R TV HV : Program 1) (head : Program 2)
    (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (x y ctx a b aTy bTy : OTerm α) (goal : Formula α)
    (transfer : LexicalChildAddressTransfer s F Decl DA R TV HV head G types)
    (ctxX : D B Γ (unary rawContext ctx x)) (ctxY : D B Γ (unary rawContext ctx y))
    (slotX : D B Γ (unary (if extras then extraSlots else baseSlots) a x))
    (slotY : D B Γ (unary (if extras then extraSlots else baseSlots) b y))
    (typedX : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx a aTy))
    (typedY : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) ctx b bTy))
    (forward : D B Γ (programGraph (exchangeProjection false head Decl rawExchangeBag) (suc z) ![a,b]))
    (reverse : D B Γ (programGraph (exchangeProjection false head Decl rawExchangeBag) (suc z) ![b,a]))
    (use : SharedSlotBags B Γ i G types extras x y goal) : D B Γ goal := by
  let read := if extras then extraSlots else baseSlots
  apply readerTyping s F Decl DA R TV HV ctx a aTy goal typedX
  intro β j Δ left keep parsedX
  have dst := renameInto typedY j Δ keep
  rw [lexicalReportRename] at dst
  apply readerTyping s F Decl DA R TV HV (ctx.relabel j) (b.relabel j) (bTy.relabel j) (goal.relabel j) dst
  intro γ k Θ right stay parsedY
  let ren := k ∘ j
  let all := keepComp keep stay
  have parsed := renameInto parsedX k Θ stay
  simp only [parserRename,sucRelabel] at parsed
  apply exact_SharedConstructorBagsFromAddressFold i G types extras B γ Θ
    (x.relabel ren) (y.relabel ren) (ctx.relabel ren) (a.relabel ren) (b.relabel ren) (left.relabel k) right
    ((goal.relabel j).relabel k)
    (moveReport ren Θ all rawContext ctx x ctxX) (moveReport ren Θ all rawContext ctx y ctxY)
    (moveReport ren Θ all read a x slotX) (moveReport ren Θ all read b y slotY)
    (actualPayload (a.relabel ren) (left.relabel k) (by simpa only [ren,Term.relabel_relabel] using parsed))
    (actualPayload (b.relabel ren) right (by simpa only [ren,Term.relabel_relabel] using parsedY))
  · intro δ l Ξ u v keep' foldX foldY
    let full := l ∘ ren
    have keep'' := keepComp all keep'
    have src' := renameInto typedX full Ξ keep''
    have dst' := renameInto typedY full Ξ keep''
    rw [lexicalReportRename] at src' dst'
    have f := renameInto forward full Ξ keep''
    have r := renameInto reverse full Ξ keep''
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at f r
    have actualX := renameInto parsed l Ξ keep'
    have actualY := renameInto parsedY l Ξ keep'
    simp only [parserRename,sucRelabel] at actualX actualY
    exact exact_OpenLexicalExchangeAddressSlots s F Decl DA R TV HV head G types transfer
      B δ Ξ (ctx.relabel full) (a.relabel full) (b.relabel full) (aTy.relabel full) (bTy.relabel full)
      ((left.relabel k).relabel l) (right.relabel l) u v src' dst'
      (by simpa only [full,ren,Term.relabel_relabel] using actualX)
      (by simpa only [full,ren,Term.relabel_relabel] using actualY) f r
      (by simpa only [full,ren,Term.relabel_relabel] using foldX)
      (by simpa only [full,ren,Term.relabel_relabel] using foldY)
  · intro δ l Ξ scratch bag further hx hy cx cy
    have done := finishRead i G types extras x y goal ren all use δ l Ξ scratch bag further hx hy cx cy
    simpa only [ren,formulaRelabelComposition] using done

private theorem byEither (p q : Formula α) {goal : Formula α}
    (held : D B Γ (p ⊔ q)) (left : D B (p :: Γ) goal) (right : D B (q :: Γ) goal) : D B Γ goal := by
  obtain ⟨d⟩ := held
  obtain ⟨l⟩ := left
  obtain ⟨r⟩ := right
  exact ⟨disjunctionElimination d (.implicationIntroduction l) (.implicationIntroduction r)⟩

set_option maxHeartbeats 850000 in
theorem exact_OpenTypedConstructorSlotBags : OpenTypedConstructorSlotBags := by
  intro s F Decl DA R TV HV head i G types extras B α Γ x y ctx a b aTy bTy goal read A
    transfer ctxX ctxY slotX slotY typedX typedY relation use
  let forwardBag := programGraph rawExchangeBag (suc z) ![a,b]
  let reverseBag := programGraph rawExchangeBag (suc z) ![b,a]
  let X := exchangeProjection false head Decl rawExchangeBag
  let recursive := programGraph X (suc z) ![a,b] ⊓ programGraph X (suc z) ![b,a]
  have move (Δ : List (Formula α)) (keep : ∀ f ∈ Γ, f ∈ Δ) {f : Formula α} :
      D B Γ f → D B Δ f := fun held => held.map (Derivation.weakening keep)
  have finish (Δ : List (Formula α)) (keep : ∀ f ∈ Γ, f ∈ Δ) :
      SharedSlotBags B Δ i G types extras x y goal := by
    intro β j Θ scratch bag stay left right packedLeft packedRight
    exact use β j Θ scratch bag (fun f h => stay f (keep f h)) left right packedLeft packedRight
  unfold slotExchange at relation
  apply byEither (eqn a b) (forwardBag ⊔ (reverseBag ⊔ recursive)) relation
  · let Δ := eqn a b :: Γ
    let keep : ∀ f ∈ Γ, f ∈ Δ := fun f h => List.mem_cons_of_mem _ h
    exact exact_OpenEqualConstructorSlotBags i G types extras B α Δ x y ctx a b goal
      (move Δ keep ctxX) (move Δ keep ctxY) (move Δ keep slotX) (move Δ keep slotY) hyp (finish Δ keep)
  · let Δ := (forwardBag ⊔ (reverseBag ⊔ recursive)) :: Γ
    apply byEither forwardBag (reverseBag ⊔ recursive) (hyp (Γ := Γ))
    · let Θ := forwardBag :: Δ
      let keep : ∀ f ∈ Γ, f ∈ Θ := fun f h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      exact bagBranch i G types extras x y ctx a b goal
        (move Θ keep ctxX) (move Θ keep ctxY) (move Θ keep slotX) (move Θ keep slotY) hyp (finish Θ keep)
    · let Θ := (reverseBag ⊔ recursive) :: Δ
      apply byEither reverseBag recursive (hyp (Γ := Δ))
      · let Ξ := reverseBag :: Θ
        let keep : ∀ f ∈ Γ, f ∈ Ξ :=
          fun f h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        apply bagBranch i G types extras y x ctx b a goal
          (move Ξ keep ctxY) (move Ξ keep ctxX) (move Ξ keep slotY) (move Ξ keep slotX) hyp
        intro β j Ψ scratch bag stay right left packedRight packedLeft
        exact finish Ξ keep β j Ψ scratch bag stay left right packedLeft packedRight
      · let Ξ := recursive :: Θ
        let keep : ∀ f ∈ Γ, f ∈ Ξ :=
          fun f h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have both : D B Ξ recursive := hyp
        exact recursiveBranch s F Decl DA R TV HV head i G types extras x y ctx a b aTy bTy goal transfer
          (move Ξ keep ctxX) (move Ξ keep ctxY) (move Ξ keep slotX) (move Ξ keep slotY)
          (move Ξ keep typedX) (move Ξ keep typedY) (andL both) (andR both) (finish Ξ keep)

#print axioms exact_OpenEqualConstructorSlotBags
#print axioms exact_OpenTypedConstructorSlotBags

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSlotBagsProofV1
