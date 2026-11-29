module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinMalformedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique headTransport outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqn z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc congSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldInductionTargets
open NumberedWindowInternalSparseFieldInductionProof (atTerm)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserThinMalformedProof (rejectMalformed)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember tailMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2 (exact_SparseParsedCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsProofV2
  (exact_MatrixConsImageCases exact_ParsedConsMemberCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceSyntaxV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp impI wk mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem makeOccurrence (p : Program 3) (input depth source key seed : OTerm α)
    (member : D B Γ (memberGraph source seed))
    (value : D B Γ (programGraph (singletonMatrixValue p) (suc key) ![input,depth,seed])) :
    D B Γ (occurrence p input depth source key) := by
  obtain ⟨row⟩ := andI member value
  refine ⟨Derivation.existentialIntroduction (emb seed) ?_⟩
  rw [occurrenceWitness]
  exact row

private theorem memberToParent (p : Program 3) (input depth source h t key : OTerm α)
    (cell : D B Γ (ID1Completion.InternalListCodecSupportProof.consGraph source h t))
    (found : D B Γ (occurrence p input depth t key)) :
    D B Γ (occurrence p input depth source key) := by
  obtain ⟨d⟩ := found
  let j : α → α ⊕ Fin 1 := Sum.inl
  let row := occurrenceBody p input depth t key
  let Δ := row :: Γ.map weaken
  have keep (f : Formula α) (present : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,present,rfl⟩)
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have own : D B Δ row := hyp
  obtain ⟨introduced⟩ := makeOccurrence p (input.relabel j) (depth.relabel j)
    (source.relabel j) (key.relabel j) (.var (.inr 0))
    (tailMember (source.relabel j) (h.relabel j) (t.relabel j) _ c (andL own)) (andR own)
  rw [← occurrenceRename] at introduced
  exact ⟨Derivation.existentialElimination d introduced⟩

private theorem useReport (p : Program 3) (input depth raw key source output mapped : OTerm α)
    (every : D B Γ (everyReport p input depth raw key))
    (observed : D B Γ (observations p input depth raw key source output mapped)) :
    D B Γ (occurrence p input depth source key) := by
  have row := elimination B α 3 Γ (reportBody p input depth raw key)
    (fun i => emb (![source,output,mapped] i)) every
  rw [reportWitness] at row
  exact mp row observed

private theorem reportForAny (p : Program 3) (input depth raw key : OTerm α)
    (row : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (source output mapped : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (observations p (input.relabel j) (depth.relabel j) (raw.relabel j)
        (key.relabel j) source output mapped) →
      D B Δ (occurrence p (input.relabel j) (depth.relabel j) source (key.relabel j))) :
    D B Γ (everyReport p input depth raw key) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (reportBody p input depth raw key)
  let j : α → α ⊕ Fin 3 := Sum.inl
  let source : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let output : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let mapped : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let own := observations p (input.relabel j) (depth.relabel j) (raw.relabel j) (key.relabel j)
    source output mapped
  let Δ := own :: Γ.map (fun f => f.relabel j)
  have keep (f : Formula α) (present : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,present,rfl⟩)
  exact impI (row _ j Δ source output mapped keep hyp)

private theorem zeroReport (p : Program 3) (input depth key : OTerm α) :
    D B Γ (everyReport p input depth z key) := by
  apply reportForAny
  intro β j Δ source output mapped _ row
  rw [zRelabel] at row
  let I := input.relabel j
  let T := depth.relabel j
  let k := key.relabel j
  have emits := exact_MatrixEmptyArgumentValue p B β Δ I T
  have eq := valueUnique (matrixArgumentValue p) output z ![I,T,z] (andL (andR row)) emits
  have parsed := moveUnary parser (suc mapped) output z eq (andL (andR (andR row)))
  obtain ⟨same⟩ := valueUnique parser (suc mapped) (suc z) ![z] parsed exact_OriginalSparseParserNil
  have impossible : D B Δ (memberGraph z k) :=
    headTransport scratchMember (suc z) mapped z ![k] ⟨cancelSuc same⟩ (andR (andR (andR row)))
  obtain ⟨bad⟩ := exact_NoScratchNilMember k impossible
  exact ⟨Derivation.explosion bad⟩

private theorem malformedReport (p : Program 3) (input depth raw key : OTerm α)
    (rejected : D B Γ (parserGraph z raw)) : D B Γ (everyReport p input depth raw key) := by
  apply reportForAny
  intro β j Δ source output mapped keep row
  have denied := renameInto rejected j Δ keep
  simp only [parserGraph,programRename,inputsRename,zRelabel] at denied
  obtain ⟨same⟩ := valueUnique parser (suc source) z ![raw.relabel j] (andL row) denied
  exact ⟨Derivation.explosion (sucNeZeroApply same)⟩

private theorem matrixInput (p : Program 3) (input depth raw next output : OTerm α)
    (equal : D B Γ (eqn raw next))
    (original : D B Γ (programGraph (matrixArgumentValue p) output ![input,depth,raw])) :
    D B Γ (programGraph (matrixArgumentValue p) output ![input,depth,next]) := by
  unfold programGraph at original ⊢
  apply graphInputTransport B α 3 Γ _ output ![input,depth,raw] ![input,depth,next] _ original
  intro k
  rw [onEquality]
  exact Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩
    (Fin.cases equal (fun i => Fin.elim0 i))) k

private theorem sameTail (h t otherH otherT : OTerm α)
    (equation : D B Γ (eqn (rawCons h t) (rawCons otherH otherT))) :
    D B Γ (eqn t otherT) := by
  have ref := canonicalCell (body := B) (Γ := Γ) h t
  have other := canonicalCell (body := B) (Γ := Γ) otherH otherT
  have moved := moveUnary cellTail t (rawCons h t) (rawCons otherH otherT) equation (andR (andR ref))
  exact valueUnique cellTail t otherT ![rawCons otherH otherT] moved (andR (andR other))

private theorem reindexReport (p : Program 3) (input depth raw next key : OTerm α)
    (equal : D B Γ (eqn raw next))
    (prior : D B Γ (everyReport p input depth raw key)) :
    D B Γ (everyReport p input depth next key) := by
  obtain ⟨e⟩ := equal
  have moved := Derivation.equalityElimination (motive p input depth key) (emb raw) (emb next) e
  change Derivation B Γ (atCode (motive p input depth key) raw) →
    Derivation B Γ (atCode (motive p input depth key) next) at moved
  simp only [motiveAtCode] at moved
  obtain ⟨held⟩ := prior
  exact ⟨moved held⟩

private theorem liftConsOccurrence (p : Program 3) (input depth h t source output mapped ts key : OTerm α)
    (cell : D B Γ (ID1Completion.InternalListCodecSupportProof.consGraph source h ts))
    (tailParsed : D B Γ (parserGraph (suc ts) t))
    (prior : D B Γ (everyReport p input depth t key))
    (matrix : D B Γ (programGraph (matrixArgumentValue p) output ![input,depth,rawCons h t]))
    (image : D B Γ (parserGraph (suc mapped) output))
    (seen : D B Γ (memberGraph mapped key)) :
    D B Γ (occurrence p input depth source key) := by
  apply exact_MatrixConsImageCases p B α Γ input depth h t output
    (occurrence p input depth source key) matrix
  intro β j Δ first rest keep term mappedTail equation
  rw [occurrenceRename]
  let I := input.relabel j
  let E := depth.relabel j
  let H := h.relabel j
  let T := t.relabel j
  let S := source.relabel j
  let C := ts.relabel j
  let K := key.relabel j
  have decoded := renameInto image j Δ keep
  simp only [parserGraph,programRename,inputsRename,sucRelabel] at decoded
  have belongs := renameInto seen j Δ keep
  rw [graphRename] at belongs
  apply exact_ParsedConsMemberCases B β Δ first rest (output.relabel j) (mapped.relabel j) K
    (occurrence p I E S K) equation decoded belongs
  · intro γ k Θ retain isHead
    rw [occurrenceRename]
    have cell' := renameInto cell (k ∘ j) Θ (keepThrough j k keep retain)
    rw [consGraphRename] at cell'
    have member := headMember (S.relabel k) (H.relabel k) (C.relabel k) (H.relabel k)
      (by simpa only [S,H,C,Term.relabel_relabel] using cell') ⟨refl _⟩
    have term' := renameInto term k Θ retain
    simp only [programRename,sucRelabel,tripleInputsRename] at term'
    obtain ⟨e⟩ := isHead
    exact makeOccurrence p (I.relabel k) (E.relabel k) (S.relabel k) (K.relabel k) (H.relabel k)
      member (outputTransport (singletonMatrixValue p) (suc (first.relabel k)) (suc (K.relabel k))
        ![I.relabel k,E.relabel k,H.relabel k] ⟨congSuc e⟩ term')
  · intro γ k Θ tailImage retain tailGraph tailMem
    rw [occurrenceRename]
    have cell' := renameInto cell (k ∘ j) Θ (keepThrough j k keep retain)
    rw [consGraphRename] at cell'
    have old := renameInto tailParsed (k ∘ j) Θ (keepThrough j k keep retain)
    simp only [parserGraph,programRename,inputsRename,sucRelabel] at old
    have matrix' := renameInto mappedTail k Θ retain
    simp only [programRename,tripleInputsRename] at matrix'
    have prior' := renameInto prior (k ∘ j) Θ (keepThrough j k keep retain)
    rw [everyReportRename] at prior'
    have next := useReport p (I.relabel k) (E.relabel k) (T.relabel k) (K.relabel k)
      (C.relabel k) (rest.relabel k) tailImage
      (by simpa only [I,E,T,K,Term.relabel_relabel] using prior')
      (andI (by simpa only [parserGraph,C,T,Term.relabel_relabel] using old)
        (andI matrix' (andI tailGraph tailMem)))
    exact memberToParent p (I.relabel k) (E.relabel k) (S.relabel k) (H.relabel k)
      (C.relabel k) (K.relabel k) (by simpa only [S,H,C,Term.relabel_relabel] using cell') next

private theorem unfoldCons (p : Program 3) (input depth raw h t key source output mapped : OTerm α)
    (cell : D B Γ (consGraph raw h t))
    (prior : D B Γ (everyReport p input depth t key))
    (obs : D B Γ (observations p input depth raw key source output mapped)) :
    D B Γ (occurrence p input depth source key) := by
  have rawCode := consEquation raw h t cell
  apply exact_SparseParsedCases B α Γ raw source (occurrence p input depth source key) (andL obs)
  · intro Δ keep eq _
    obtain ⟨code⟩ := rawCode
    obtain ⟨zero⟩ := eq
    exact ⟨Derivation.explosion (sucNeZeroApply (trans (symm (Derivation.weakening keep code)) zero))⟩
  · intro β j Δ head tail ts keep shaped _ tailParsed sourceCell
    rw [occurrenceRename]
    let I := input.relabel j
    let E := depth.relabel j
    let T := t.relabel j
    let K := key.relabel j
    have prior' := renameInto prior j Δ keep
    rw [everyReportRename] at prior'
    have shape := renameInto cell j Δ keep
    rw [NumberedWindowInternalSparseFieldExistentialProof.consGraphRename] at shape
    obtain ⟨code⟩ := consEquation (raw.relabel j) (h.relabel j) T shape
    obtain ⟨s⟩ := shaped
    have tails := sameTail (h.relabel j) T head tail ⟨trans (symm code) s⟩
    have matrix := renameInto (andL (andR obs)) j Δ keep
    simp only [programRename,tripleInputsRename] at matrix
    have matrix' := matrixInput p I E (raw.relabel j) (rawCons head tail) (output.relabel j) ⟨s⟩ matrix
    have image := renameInto (andL (andR (andR obs))) j Δ keep
    simp only [parserGraph,programRename,inputsRename,sucRelabel] at image
    have found := renameInto (andR (andR (andR obs))) j Δ keep
    rw [graphRename] at found
    exact liftConsOccurrence p I E head tail (source.relabel j) (output.relabel j)
      (mapped.relabel j) ts K sourceCell tailParsed
      (reindexReport p I E T tail K tails prior') matrix' image found

private theorem consReport (p : Program 3) (input depth raw h t key : OTerm α)
    (cell : D B Γ (consGraph raw h t))
    (prior : D B Γ (everyReport p input depth t key)) :
    D B Γ (everyReport p input depth raw key) := by
  apply reportForAny
  intro β j Δ source output mapped keep obs
  have c := renameInto cell j Δ keep
  rw [NumberedWindowInternalSparseFieldExistentialProof.consGraphRename] at c
  have ih := renameInto prior j Δ keep
  rw [everyReportRename] at ih
  exact unfoldCons p (input.relabel j) (depth.relabel j) (raw.relabel j) (h.relabel j)
    (t.relabel j) (key.relabel j) source output mapped c ih obs

private theorem gapLaw (p : Program 3) (input depth key : OTerm α) :
    D B Γ (gapRule (motive p input depth key)) := by
  let raw : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let bad := malformed raw
  have h : D B (bad :: Γ.map weaken) bad := hyp
  obtain ⟨done⟩ := malformedReport p (input.relabel Sum.inl) (depth.relabel Sum.inl) raw
    (key.relabel Sum.inl) (rejectMalformed raw h)
  exact ⟨Derivation.universalIntroduction (Derivation.implicationIntroduction done)⟩

private theorem consLaw (p : Program 3) (input depth key : OTerm α) :
    D B Γ (consRule (motive p input depth key)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (consBody (motive p input depth key))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let raw : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph raw h t
  let I := everyReport p (input.relabel j) (depth.relabel j) t (key.relabel j)
  let Δ := I :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (motive p input depth key) 2).imp (atIndex (motive p input depth key) 0)))
  simp only [motiveAtIndex]
  have cell : D B Δ C := ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have prior : D B Δ I := hyp
  obtain ⟨done⟩ := consReport p (input.relabel j) (depth.relabel j) raw h t (key.relabel j) cell prior
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_MatrixRawOccurrence : MatrixRawOccurrence := by
  intro p B α Γ input depth raw key source output mapped observed
  have base : D B Γ (atCode (motive p input depth key) z) := by
    rw [motiveAtCode]
    exact zeroReport p input depth key
  have all := atTerm B α Γ (motive p input depth key) raw
    (andI base (andI (gapLaw p input depth key) (consLaw p input depth key)))
  rw [motiveAtCode] at all
  exact useReport p input depth raw key source output mapped all observed

#print axioms exact_MatrixRawOccurrence

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceOccurrenceProofV2
