module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof

/-! Frozen target SHA-256 `80f972af1f6dd6a5f0130e615741a0d72ea720342417ec6634427458a029d7df`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename outputTransport valueUnique zeroSuccessorCases)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecDecompositionSupportProof (nonzeroRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursion (drop)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph dropRename)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc zRelabel sucRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename unaryRename inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_OpenSelectTapeDecoder)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectParsed rawSelectDrop)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp impI mp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectDecoded)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem moveSelectTapeShape (q p f ann label bs es flag index domains : OTerm α)
    (extra : Bool) (j : α → β) (Δ : List (Formula β)) (keep : ∀ g ∈ Γ, g.relabel j ∈ Δ)
    (h : SelectTapeShape B Γ q p f ann label bs es flag index domains extra) :
    SelectTapeShape B Δ (q.relabel j) (p.relabel j) (f.relabel j) (ann.relabel j) (label.relabel j)
      (bs.relabel j) (es.relabel j) (flag.relabel j) (index.relabel j) (domains.relabel j) extra := by
  refine ⟨?_,?_,?_⟩
  · simpa only [eqnRelabel,labelOutput,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil,sucRelabel]
      using renameInto h.numbered j Δ keep
  · simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]
      using renameInto h.payloadFields j Δ keep
  · cases extra
    · have zero : D B Γ (eqn flag z) := h.flagValue
      change D B Δ (eqn (flag.relabel j) z)
      simpa only [eqnRelabel,zRelabel] using renameInto zero j Δ keep
    · obtain ⟨n,run⟩ : ∃ n : OTerm α, D B Γ (eqn flag (suc n)) := h.flagValue
      exact ⟨n.relabel j,by simpa only [eqnRelabel,sucRelabel] using renameInto run j Δ keep⟩

theorem parsedPayloadReport (code raw : OTerm α) (h : D B Γ (parserGraph (suc code) raw)) :
    D B Γ (unary parsedPayload code raw) := by
  apply compositionValue predecessor (Fin.cons parser Fin.elim0) code ![raw] ![suc code] (predecessorSuccessor code)
  intro i
  obtain rfl := Fin.eq_zero i
  exact h

private theorem runRename (P : Program 3) (value q w r : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ g ∈ Γ, g.relabel j ∈ Δ)
    (h : D B Γ (programGraph P value ![q,w,r])) :
    D B Δ (programGraph P (value.relabel j) ![q.relabel j,w.relabel j,r.relabel j]) := by
  simpa only [programRename,tripleInputsRename] using renameInto h j Δ keep

private theorem bitRename (P : Program 3) (q w r : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ g ∈ Γ, g.relabel j ∈ Δ)
    (h : D B Γ (bit P ![q,w,r])) :
    D B Δ (bit P ![q.relabel j,w.relabel j,r.relabel j]) := by
  simpa only [bit,sucRelabel,zRelabel] using runRename P (suc z) q w r j Δ keep h

private theorem nonzeroFromRun (P : Program 3) (q w r value : OTerm α)
    (run : D B Γ (programGraph P value ![q,w,r]))
    (positive : D B Γ (bit (nonzeroBit P) ![q,w,r])) :
    D B Γ ((eqn value z).not) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let same := eqn value z
  have zero : D B (same :: Γ) (programGraph P z xs) :=
    outputTransport P value z xs (show D B (same :: Γ) same from hyp) (wk run)
  have impossible := zeroBranchElim P (constantZero 3) (literal 3 1) (suc z) xs zero (wk positive)
  have eq := valueUnique (constantZero 3) (suc z) z xs impossible (constantZeroValue xs)
  exact impI (eq.map sucNeZeroApply)

theorem nonzeroSelectProbe (P : Program 3) (q w r value : OTerm α)
    (run : D B Γ (programGraph P value ![q,w,r]))
    (positive : D B Γ ((eqn value z).not)) :
    D B Γ (bit (nonzeroBit P) ![q,w,r]) := by
  apply zeroSuccessorCases Γ value _
  · exact (mp (wk positive) (show D B (eqn value z :: Γ) (eqn value z) from hyp)).map Derivation.explosion
  · intro β j Δ b keep eq
    let xs : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
    have given := runRename P value q w r j Δ keep run
    have yes := outputTransport P (value.relabel j) (suc b) xs eq given
    simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact successorBranchIntro P (constantZero 3) (literal 3 1) (suc z) b xs yes (literalGraph 1 xs)

private theorem sourceParser (q payload r f ann label bs es flag index domains code : OTerm α)
    (extra : Bool)
    (shape : SelectTapeShape B Γ q payload f ann label bs es flag index domains extra)
    (decoded : D B Γ (unary parsedPayload code (if extra then es else bs)))
    (h : D B Γ (bit (nonzeroBit rawSelectParsed) ![q,payload,r])) :
    D B Γ (parserGraph (suc code) (if extra then es else bs)) := by
  let raw := if extra then es else bs
  let goal := parserGraph (suc code) raw
  apply programCases parser ![raw] goal
  intro β j Δ out keep supplied
  have moved := moveSelectTapeShape q payload f ann label bs es flag index domains extra j Δ keep shape
  let args := if extra then es.relabel j else bs.relabel j
  have eq : raw.relabel j = args := by cases extra <;> rfl
  have report : D B Δ (parserGraph out args) := by
    rw [inputsRename,eq] at supplied
    exact supplied
  have prior : D B Δ (unary parsedPayload (code.relabel j) args) := by
    have found := renameInto decoded j Δ keep
    change D B Δ ((unary parsedPayload code raw).relabel j) at found
    rw [unaryRename,eq] at found
    exact found
  let xs : Fin 3 → OTerm β := ![q.relabel j,payload.relabel j,r.relabel j]
  have parserSeen := exact_OpenSelectTapeDecoder B β Δ (q.relabel j) (payload.relabel j) (r.relabel j)
    (f.relabel j) (ann.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j)
    (flag.relabel j) (index.relabel j) (domains.relabel j) (code.relabel j) out extra moved prior report
  have nz := nonzeroFromRun rawSelectParsed (q.relabel j) (payload.relabel j) (r.relabel j) out (andR parserSeen)
    (bitRename (nonzeroBit rawSelectParsed) q payload r j Δ keep h)
  simp only [goal,parserRename,sucRelabel,eq]
  apply zeroSuccessorCases Δ out _
  · exact (mp (wk nz) (show D B (eqn out z :: Δ) (eqn out z) from hyp)).map Derivation.explosion
  · intro γ k Θ pred stay same
    let t := args.relabel k
    let c := (code.relabel j).relabel k
    let earlier := out.relabel k
    have reported := renameInto report k Θ stay
    rw [parserRename] at reported
    have positive : D B Θ (parserGraph (suc pred) t) := outputTransport parser earlier (suc pred) ![t] same reported
    have old := renameInto prior k Θ stay
    rw [unaryRename] at old
    have codeEq := valueUnique parsedPayload pred c ![t] (parsedPayloadReport pred t positive) old
    simp only [parserRename,sucRelabel]
    exact outputTransport parser (suc pred) (suc c) ![t] (codeEq.map congSuc) positive

private theorem dropOnTape (q payload r flag index domains code suffix : OTerm α)
    (shape : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains]))))
    (decoded : D B Γ (programGraph rawSelectDecoded code ![q,payload,r]))
    (seen : D B Γ (dropGraph suffix index code)) :
    D B Γ (programGraph rawSelectDrop suffix ![q,payload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let p := rawCons (numeral 2) (packedBody [flag,index,domains])
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2)
    [flag,index,domains] (literalGraph 2 ![p])).2
  have idx := onTape (field 1) 1 index xs
    (exchangeImageUnaryTape (field 1) p payload index (shape.map ID1Completion.InternalTagArithmeticSupportProof.symm) fields.2.1)
  exact compositionValue drop ![frameSlot 1 1,rawSelectDecoded] suffix xs ![index,code] seen
    (fun i => Fin.cases idx (Fin.cases decoded (fun n => Fin.elim0 n)) i)

theorem exact_SelectSourceParseDrop : SelectSourceParseDrop := by
  intro B α Γ q payload r f ann label bs es flag index domains code extra goal shape decoded parseOK dropOK use
  let raw := if extra then es else bs
  have parsed := sourceParser q payload r f ann label bs es flag index domains code extra shape decoded parseOK
  have projected := exact_OpenSelectTapeDecoder B α Γ q payload r f ann label bs es flag index domains
    code (suc code) extra shape decoded parsed
  apply programCases drop ![index,code] goal
  intro β j Δ out keep actual
  simp only [binaryInputsRename] at actual
  have moved := moveSelectTapeShape q payload f ann label bs es flag index domains extra j Δ keep shape
  let q' := q.relabel j
  let p' := payload.relabel j
  let r' := r.relabel j
  let c := code.relabel j
  let i := index.relabel j
  have here := dropOnTape q' p' r' (flag.relabel j) i (domains.relabel j) c out moved.payloadFields
    (runRename rawSelectDecoded code q payload r j Δ keep (andL projected)) actual
  have nz := nonzeroFromRun rawSelectDrop q' p' r' out here
    (bitRename (nonzeroBit rawSelectDrop) q payload r j Δ keep dropOK)
  apply zeroSuccessorCases Δ out (goal.relabel j)
  · exact (mp (wk nz) (show D B (eqn out z :: Δ) (eqn out z) from hyp)).map Derivation.explosion
  · intro γ k Θ tail stay same
    let j' := k ∘ j
    have all (φ : Formula α) (h : φ ∈ Γ) : φ.relabel j' ∈ Θ := by
      simpa only [j',formulaRelabelComposition] using stay _ (keep φ h)
    have p : D B Θ (parserGraph (suc (code.relabel j')) (raw.relabel j')) := by
      simpa only [parserRename,sucRelabel] using renameInto parsed j' Θ all
    have copied := renameInto actual k Θ stay
    simp only [programRename,binaryInputsRename] at copied
    have d : D B Θ (dropGraph (suc tail) (index.relabel j') (code.relabel j')) := by
      have view : (Fin.cons (index.relabel j') (Fin.cons (code.relabel j') (fun n => Fin.elim0 n)) :
          Fin 2 → OTerm γ) = ![index.relabel j',code.relabel j'] := by
        funext n
        exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) n
      unfold dropGraph
      rw [view]
      simpa only [j',Term.relabel_relabel,i,c] using outputTransport drop (out.relabel k) (suc tail)
        ![i.relabel k,c.relabel k] same copied
    simpa only [j',formulaRelabelComposition] using use γ j' Θ tail all p d

#print axioms moveSelectTapeShape
#print axioms parsedPayloadReport
#print axioms nonzeroSelectProbe
#print axioms exact_SelectSourceParseDrop

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectSourceParseProofV1
