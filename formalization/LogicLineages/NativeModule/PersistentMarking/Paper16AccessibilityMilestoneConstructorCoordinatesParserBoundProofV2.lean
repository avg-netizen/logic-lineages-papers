module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinMalformedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique headTransport)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorZero predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans orderLeft orderRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn emb zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldExistentialProof (consGraphRename)
open NumberedWindowInternalSparseFieldInductionTargets
open NumberedWindowInternalSparseFieldInductionProof (atTerm)
open NumberedWindowInternalSparseFieldParser
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserThinMalformedProof (rejectMalformed)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (consFromPrepend exact_OriginalSparseParserNil)
open NumberedWindowInternalSparseFieldParserOpenConsProof (rejectedTail)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1 (exact_ScratchMemberConsCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundSyntaxV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp wk impI mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parsedOf (raw res code : OTerm α)
    (run : Nonempty (Derivation B Γ (parserGraph res raw)))
    (pred : Nonempty (Derivation B Γ (unary predecessor code res))) :
    Nonempty (Derivation B Γ (unary parsedPayload code raw)) := by
  apply compositionValue predecessor (Fin.cons parser Fin.elim0) code ![raw] ![res] pred
  intro i
  obtain rfl := Fin.eq_zero i
  exact run

private theorem emptyMember (raw code seed : OTerm α) (goal : Formula α)
    (zero : Nonempty (Derivation B Γ (unary parsedPayload z raw)))
    (seen : Nonempty (Derivation B Γ (unary parsedPayload code raw)))
    (member : Nonempty (Derivation B Γ (memberGraph code seed))) :
    Nonempty (Derivation B Γ goal) := by
  have eq := valueUnique parsedPayload code z ![raw] seen zero
  have falseMember : Nonempty (Derivation B Γ (memberGraph z seed)) :=
    headTransport scratchMember (suc z) code z ![seed] eq member
  have bad := nilRecover memberBase memberStep (suc z) ![seed] falseMember
  obtain ⟨falseEq⟩ := valueUnique memberBase (suc z) z ![seed] bad (constantZeroValue ![seed])
  exact ⟨Derivation.explosion (sucNeZeroApply falseEq)⟩

private theorem useOutput (raw seed code : OTerm α)
    (all : Nonempty (Derivation B Γ (allOutputs raw seed))) :
    Nonempty (Derivation B Γ (atOutput raw seed code)) := by
  obtain ⟨d⟩ := all
  have picked := Derivation.universalElimination (emb code) d
  rw [instantiateOutput] at picked
  exact ⟨picked⟩

private theorem liftOutput (raw seed : OTerm α)
    (row : Nonempty (Derivation B (Γ.map weaken) (allOutputsBody raw seed))) :
    Nonempty (Derivation B Γ (allOutputs raw seed)) := by
  obtain ⟨d⟩ := row
  exact ⟨Derivation.universalIntroduction d⟩

private theorem emptyAll (raw seed : OTerm α)
    (zero : Nonempty (Derivation B Γ (unary parsedPayload z raw))) :
    Nonempty (Derivation B Γ (allOutputs raw seed)) := by
  apply liftOutput
  let ρ : α → α ⊕ Fin 1 := Sum.inl
  let r := raw.relabel ρ
  let k := seed.relabel ρ
  let o : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let H := unary parsedPayload o r ⊓ memberGraph o k
  let Δ := H :: Γ.map weaken
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel ρ ∈ Δ :=
    List.mem_cons_of_mem H (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have h : Nonempty (Derivation B Δ H) := hyp
  have zero' := renameInto zero ρ Δ keep
  rw [unaryRename,zRelabel] at zero'
  exact impI (emptyMember r o k (ltF k r) zero' (andL h) (andR h))

private theorem prepend (h code cell : OTerm α)
    (coded : Nonempty (Derivation B Γ (ID1Completion.InternalListCodecSupportProof.consGraph cell h code))) :
    Nonempty (Derivation B Γ (programGraph prependResult (suc cell) ![h,suc code])) := by
  let xs : Fin 2 → OTerm α := ![h,suc code]
  let tail : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  let cons : Program 2 := .composition consCode ![.projection 0,tail]
  have ht : Nonempty (Derivation B Γ (programGraph tail code xs)) := by
    apply compositionValue predecessor (fun _ : Fin 1 => .projection 1) code xs ![suc code]
      (predecessorSuccessor code)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  have hc : Nonempty (Derivation B Γ (programGraph cons cell xs)) := by
    apply compositionValue consCode ![.projection 0,tail] cell xs ![h,code] coded
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases ht (fun k => Fin.elim0 k)) i
  apply successorBranchIntro (.projection 1) (constantZero 2) prependPayload
    (suc cell) code xs (projectionValue 1 xs)
  apply compositionValue .succ (fun _ : Fin 1 => cons) (suc cell) xs ![cell]
    (successorValue ![cell])
  intro i
  obtain rfl := Fin.eq_zero i
  exact hc

private theorem consBounds (raw h t : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph raw h t))) :
    Nonempty (Derivation B Γ (ltF h raw)) ∧ Nonempty (Derivation B Γ (ltF t raw)) := by
  obtain ⟨eq⟩ := consEquation raw h t cell
  have both := exact_OpenRawConsBounds B α Γ h t
  obtain ⟨first⟩ := both.1
  obtain ⟨last⟩ := both.2
  exact ⟨⟨orderRight h (symm eq) first⟩,⟨orderRight t (symm eq) last⟩⟩

private theorem positiveCons (r h t k out code : OTerm α)
    (rawCell : Nonempty (Derivation B Γ (consGraph r h t)))
    (previous : Nonempty (Derivation B Γ (allOutputs t k)))
    (tailRun : Nonempty (Derivation B Γ (parserGraph (suc code) t)))
    (parsed : Nonempty (Derivation B Γ (unary parsedPayload out r)))
    (member : Nonempty (Derivation B Γ (memberGraph out k))) :
    Nonempty (Derivation B Γ (ltF k r)) := by
  apply programCases consCode ![h,code] (ltF k r)
  intro β j Δ c keep coded
  rw [binaryInputsRename] at coded
  rw [orderRename]
  let R := r.relabel j
  let H := h.relabel j
  let T := t.relabel j
  let K := k.relabel j
  let O := out.relabel j
  let C := code.relabel j
  have rc := renameInto rawCell j Δ keep
  rw [consGraphRename] at rc
  have earlier := renameInto previous j Δ keep
  rw [allOutputsRename] at earlier
  have tail' := renameInto tailRun j Δ keep
  change Nonempty (Derivation B Δ ((unary parser (suc code) t).relabel j)) at tail'
  rw [unaryRename,sucRelabel] at tail'
  have parsed' := renameInto parsed j Δ keep
  rw [unaryRename] at parsed'
  have member' := renameInto member j Δ keep
  rw [graphRename] at member'
  have made := consFromPrepend (suc c) R H T (suc C) rc tail' (prepend H C c coded)
  have actual := parsedOf R (suc c) c made (predecessorSuccessor c)
  have eq := valueUnique parsedPayload O c ![R] parsed' actual
  have present : Nonempty (Derivation B Δ (memberGraph c K)) :=
    headTransport scratchMember (suc z) O c ![K] eq member'
  have bounds := consBounds R H T rc
  apply stationaryCases (exact_ScratchMemberConsCases B β Δ c H C K coded present)
  · have e : Nonempty (Derivation B (eqn H K :: Δ) (eqn H K)) := hyp
    obtain ⟨e⟩ := e
    obtain ⟨less⟩ := (wk bounds.1 : Nonempty (Derivation B (eqn H K :: Δ) (ltF H R)))
    exact ⟨orderLeft R e less⟩
  · have hit : Nonempty (Derivation B (memberGraph C K :: Δ) (memberGraph C K)) := hyp
    have result := parsedOf T (suc C) C tail' (predecessorSuccessor C)
    have b := mp (useOutput T K C (wk earlier)) (andI (wk result) hit)
    exact strictTrans K T R b (wk bounds.2)

private theorem consAt (r h t k out : OTerm α)
    (rawCell : Nonempty (Derivation B Γ (consGraph r h t)))
    (previous : Nonempty (Derivation B Γ (allOutputs t k))) :
    Nonempty (Derivation B Γ (atOutput r k out)) := by
  let H := unary parsedPayload out r ⊓ memberGraph out k
  have own : Nonempty (Derivation B (H :: Γ) H) := hyp
  apply impI
  apply optionGraphCases parser ![t] (ltF k r)
  · intro β j Δ keep no
    rw [inputsRename] at no
    rw [orderRename]
    let R := r.relabel j
    let O := out.relabel j
    let K := k.relabel j
    have rc := renameInto (wk rawCell : Nonempty (Derivation B (H :: Γ) (consGraph r h t))) j Δ keep
    rw [consGraphRename] at rc
    have parsed' := renameInto (andL own) j Δ keep
    rw [unaryRename] at parsed'
    have seen := renameInto (andR own) j Δ keep
    rw [graphRename] at seen
    have none := closedApply (rejectedTail B β R (h.relabel j) (t.relabel j)) (andI rc no)
    exact emptyMember R O K (ltF K R) (parsedOf R z z none predecessorZero) parsed' seen
  · intro β j Δ c keep tailRun
    rw [inputsRename] at tailRun
    rw [orderRename]
    have rc := renameInto (wk rawCell : Nonempty (Derivation B (H :: Γ) (consGraph r h t))) j Δ keep
    rw [consGraphRename] at rc
    have prev := renameInto (wk previous : Nonempty (Derivation B (H :: Γ) (allOutputs t k))) j Δ keep
    rw [allOutputsRename] at prev
    have parsed' := renameInto (andL own) j Δ keep
    rw [unaryRename] at parsed'
    have seen := renameInto (andR own) j Δ keep
    rw [graphRename] at seen
    exact positiveCons (r.relabel j) (h.relabel j) (t.relabel j) (k.relabel j)
      (out.relabel j) c rc prev tailRun parsed' seen

private theorem consAll (r h t seed : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph r h t)))
    (previous : Nonempty (Derivation B Γ (allOutputs t seed))) :
    Nonempty (Derivation B Γ (allOutputs r seed)) := by
  apply liftOutput
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := Γ.map weaken
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ := List.mem_map.mpr ⟨f,hf,rfl⟩
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have ih := renameInto previous j Δ keep
  rw [allOutputsRename] at ih
  exact consAt (r.relabel j) (h.relabel j) (t.relabel j) (seed.relabel j) (.var (.inr 0)) c ih

private theorem gapLaw (seed : OTerm α) :
    Nonempty (Derivation B Γ (gapRule (motive seed))) := by
  let r : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let bad := malformed r
  have hb : Nonempty (Derivation B (bad :: Γ.map weaken) bad) := hyp
  have none := rejectMalformed r hb
  have parsed := parsedOf r z z none predecessorZero
  obtain ⟨done⟩ := emptyAll r (seed.relabel Sum.inl) parsed
  exact ⟨Derivation.universalIntroduction (Derivation.implicationIntroduction done)⟩

private theorem consLaw (seed : OTerm α) :
    Nonempty (Derivation B Γ (consRule (motive seed))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (consBody (motive seed))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let r : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph r h t
  let I := allOutputs t (seed.relabel j)
  let Δ := I :: C :: Γ.map (fun f => f.relabel j)
  change Nonempty (Derivation B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (motive seed) 2).imp (atIndex (motive seed) 0))))
  simp only [motiveIndex]
  have cell : Nonempty (Derivation B Δ C) :=
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have prev : Nonempty (Derivation B Δ I) := hyp
  obtain ⟨done⟩ := consAll r h t (seed.relabel j) cell prev
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_ParserMemberBound : ParserMemberBound := by
  intro B α Γ raw code seed parsed member
  have base : Nonempty (Derivation B Γ (atCode (motive seed) z)) := by
    rw [motiveCode]
    exact emptyAll z seed (parsedOf z (suc z) z exact_OriginalSparseParserNil (predecessorSuccessor z))
  have all := atTerm B α Γ (motive seed) raw (andI base (andI (gapLaw seed) (consLaw seed)))
  rw [motiveCode] at all
  exact mp (useOutput raw seed code all) (andI parsed member)

#print axioms exact_ParserMemberBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2
