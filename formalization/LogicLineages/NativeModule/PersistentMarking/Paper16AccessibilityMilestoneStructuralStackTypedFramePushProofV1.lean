module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsBuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Admitted sparse environments remain exact under push and pop.
Frozen target SHA-256 `f03b6ebb8be82cb4f51f9038ab5d77f6f0bec2637a04ba304728f836eeb0c20b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique headTransport outputTransport programRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParser (parser prependPayload prependResult)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenChecks (exact_OpenNilRow)
open NumberedWindowInternalSparseFieldParserOpenConsBuildProof (consFromPrepend)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename parserRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextTail)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameFold)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2 (exact_TypedFrameFoldNil exact_TypedFrameFoldCons)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
  (exact_CheckedFrameAtParse exact_CheckedFrameParserCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1 (exact_TypedFrameFoldConsCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (src dst bare : OTerm α) (j : α → β) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem prependParser (entry bare scratch code : OTerm α)
    (old : G B Γ parser (suc scratch) ![bare])
    (cons : G B Γ consCode code ![entry,scratch]) :
    G B Γ parser (suc code) ![rawCons entry bare] := by
  let xs : Fin 2 → OTerm α := ![entry,suc scratch]
  let pred : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  have payload : G B Γ pred scratch xs := by
    apply compositionValue predecessor (fun _ : Fin 1 => .projection 1) scratch xs ![suc scratch]
      (predecessorSuccessor scratch)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  let addHead : Program 2 := .composition consCode ![.projection 0,pred]
  have packed : G B Γ addHead code xs := by
    apply compositionValue consCode ![.projection 0,pred] code xs ![entry,scratch] cons
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases payload (fun j => Fin.elim0 j)) i
  have tagged : G B Γ prependPayload (suc code) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => addHead) (suc code) xs ![code] (successorValue ![code])
    intro i
    obtain rfl := Fin.eq_zero i
    exact packed
  have row : G B Γ prependResult (suc code) xs :=
    successorBranchIntro (.projection 1) (constantZero 2) prependPayload (suc code) scratch xs
      (projectionValue 1 xs) tagged
  exact consFromPrepend (suc code) (rawCons entry bare) entry bare (suc scratch) (consGraph entry bare) old row

private theorem sameTail (ty tail prior : OTerm α)
    (h : Nonempty (Derivation B Γ (eqn (rawCons ty tail) (rawCons ty prior)))) :
    Nonempty (Derivation B Γ (eqn tail prior)) := by
  obtain ⟨first⟩ := canonicalCell (body := B) (Γ := Γ) ty tail
  obtain ⟨second⟩ := canonicalCell (body := B) (Γ := Γ) ty prior
  have read : G B Γ cellTail tail ![rawCons ty prior] :=
    headTransport cellTail tail (rawCons ty tail) (rawCons ty prior) Fin.elim0 h
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight first)⟩
  exact valueUnique cellTail tail prior ![rawCons ty prior] read
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight second)⟩

theorem exact_CheckedFrameNil : CheckedFrameNil := by
  intro scalar B α Γ dst
  have parsed : G B Γ parser (suc z) ![z] := (exact_OpenNilRow B α).map (fun h => weakenClosed h Γ)
  exact (exact_CheckedFrameAtParse scalar B α Γ dst dst z z parsed).mpr
    (exact_TypedFrameFoldNil scalar B α Γ dst)

private theorem pushFromParsed (scalar : Program 1) (src dst bare ty arg raw scratch : OTerm α)
    (valid : G B Γ scalar (suc z) ![arg])
    (address : Nonempty (Derivation B Γ (addressReport arg dst ty raw)))
    (parsed : G B Γ parser (suc scratch) ![bare])
    (folded : G B Γ (typedFrameFold scalar) (suc src) ![scratch,dst]) :
    G B Γ (checkedFrame scalar) (suc z)
      ![frameTerm (rawCons ty src) dst (rawCons (rawCons ty arg) bare)] := by
  let entry := rawCons ty arg
  let goal := programGraph (checkedFrame scalar) (suc z)
    ![frameTerm (rawCons ty src) dst (rawCons entry bare)]
  apply programCases consCode ![entry,scratch] goal
  intro β j Δ code keep fresh
  simp only [binaryInputsRename,entry,rawConsRename] at fresh
  have addr := renameInto address j Δ keep
  rw [addressReportRename] at addr
  have admitted := renameInto valid j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at admitted
  have seen := renameInto parsed j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel] at seen
  have old := renameInto folded j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel] at old
  let head := rawCons (ty.relabel j) (arg.relabel j)
  let oldSrc := src.relabel j
  let dest := dst.relabel j
  let rest := bare.relabel j
  have parseNew := prependParser head rest (scratch.relabel j) code seen fresh
  have foldedNew := exact_TypedFrameFoldCons scalar B β Δ (ty.relabel j) (arg.relabel j)
    (scratch.relabel j) code oldSrc dest (raw.relabel j) fresh addr admitted old
  simp only [goal,programRename,unaryInputsRename,frameRename,rawConsRename,sucRelabel,zRelabel,entry]
  exact (exact_CheckedFrameAtParse scalar B β Δ (rawCons (ty.relabel j) oldSrc) dest
    (rawCons head rest) code parseNew).mpr foldedNew

theorem exact_CheckedFramePush : CheckedFramePush := by
  intro scalar B α Γ src dst bare ty arg raw valid address held
  let goal := programGraph (checkedFrame scalar) (suc z) ![frameTerm (rawCons ty src) dst (rawCons (rawCons ty arg) bare)]
  apply exact_CheckedFrameParserCases scalar B α Γ src dst bare goal held
  intro β j Δ scratch keep parsed folded
  have addr := renameInto address j Δ keep
  rw [addressReportRename] at addr
  have admitted := renameInto valid j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at admitted
  simp only [goal,programRename,unaryInputsRename,frameRename,rawConsRename,sucRelabel,zRelabel]
  exact pushFromParsed scalar (src.relabel j) (dst.relabel j) (bare.relabel j) (ty.relabel j) (arg.relabel j)
    (raw.relabel j) scratch admitted addr parsed folded

private theorem popFromParsed (scalar : Program 1)
    (src dst bare ty arg tailCode fullCode : OTerm α)
    (tailParse : G B Γ parser (suc tailCode) ![bare])
    (fullParse : G B Γ parser (suc fullCode) ![rawCons (rawCons ty arg) bare])
    (full : G B Γ (typedFrameFold scalar) (suc (rawCons ty src)) ![fullCode,dst]) :
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] := by
  let goal := programGraph (checkedFrame scalar) (suc z) ![frameTerm src dst bare]
  apply programCases consCode ![rawCons ty arg,tailCode] goal
  intro β j Δ code keep consumed
  simp only [binaryInputsRename,rawConsRename] at consumed
  let head := rawCons (ty.relabel j) (arg.relabel j)
  let former := src.relabel j
  let rest := bare.relabel j
  let dest := dst.relabel j
  let tail := tailCode.relabel j
  have pTail := renameInto tailParse j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel] at pTail
  have pFull := renameInto fullParse j Δ keep
  simp only [programRename,unaryInputsRename,rawConsRename,sucRelabel] at pFull
  have given := renameInto full j Δ keep
  simp only [programRename,binaryInputsRename,rawConsRename,sucRelabel] at given
  have pBuilt := prependParser head rest tail code pTail consumed
  have eq := (valueUnique parser (suc (fullCode.relabel j)) (suc code) ![rawCons head rest] pFull pBuilt).map cancelSuc
  have running := headTransport (typedFrameFold scalar) (suc (rawCons (ty.relabel j) former))
    (fullCode.relabel j) code ![dest] eq given
  let target := programGraph (checkedFrame scalar) (suc z) ![frameTerm former dest rest]
  simp only [goal,programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel]
  apply exact_TypedFrameFoldConsCases scalar B β Δ (ty.relabel j) (arg.relabel j) code tail
    (rawCons (ty.relabel j) former) dest target consumed running
  intro γ k omega prior stay previous _ sourceEq
  simp only [rawConsRename] at sourceEq
  have tailSame := sameTail ((ty.relabel j).relabel k) (former.relabel k) prior sourceEq
  have actual := outputTransport (typedFrameFold scalar) (suc prior) (suc (former.relabel k))
    ![tail.relabel k,dest.relabel k] (tailSame.map (fun x => ID1Completion.InternalTagArithmeticSupportProof.congSuc (symm x))) previous
  have parsed := renameInto (show G B Δ parser (suc tail) ![rest] from pTail) k omega stay
  simp only [programRename,unaryInputsRename,sucRelabel] at parsed
  simp only [target,programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel]
  exact (exact_CheckedFrameAtParse scalar B γ omega (former.relabel k) (dest.relabel k) (rest.relabel k)
    (tail.relabel k) parsed).mpr actual

theorem exact_CheckedFramePop : CheckedFramePop := by
  intro scalar B α Γ src dst bare ty arg held
  let goal := programGraph (checkedFrame scalar) (suc z) ![frameTerm src dst bare]
  apply exact_CheckedFrameParserCases scalar B α Γ (rawCons ty src) dst (rawCons (rawCons ty arg) bare) goal held
  intro β j Δ code keep parsed folded
  simp only [rawConsRename] at parsed folded
  apply exact_ParsedContextTail B β Δ (rawCons (ty.relabel j) (arg.relabel j)) (bare.relabel j)
    code (goal.relabel j) parsed
  intro γ k omega tail stay earlier
  have parsedFull := renameInto parsed k omega stay
  simp only [programRename,unaryInputsRename,sucRelabel,rawConsRename] at parsedFull
  have baked := renameInto folded k omega stay
  simp only [programRename,binaryInputsRename,sucRelabel,rawConsRename] at baked
  simp only [goal,programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel]
  have returned := popFromParsed scalar ((src.relabel j).relabel k) ((dst.relabel j).relabel k)
    ((bare.relabel j).relabel k) ((ty.relabel j).relabel k) ((arg.relabel j).relabel k)
    tail (code.relabel k) earlier parsedFull baked
  let prior := frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j)
  let term := frameTerm ((src.relabel j).relabel k) ((dst.relabel j).relabel k) ((bare.relabel j).relabel k)
  let before : Fin 1 → OTerm β := Fin.cons prior (fun i => Fin.elim0 i)
  have tape : (fun i => (before i).relabel k) = (![term] : Fin 1 → OTerm γ) := by
    funext i
    obtain rfl := Fin.eq_zero i
    change prior.relabel k = term
    exact frameRename _ _ _ k
  change Nonempty (Derivation B omega (programGraph (checkedFrame scalar) (suc z)
    (fun i => (before i).relabel k)))
  rw [tape]
  exact returned

#print axioms exact_CheckedFrameNil
#print axioms exact_CheckedFramePush
#print axioms exact_CheckedFramePop

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushProofV1

