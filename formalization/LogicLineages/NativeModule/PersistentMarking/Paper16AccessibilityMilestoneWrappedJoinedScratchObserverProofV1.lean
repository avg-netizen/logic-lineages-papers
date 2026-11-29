module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchObserverTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnObserverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof

/-! Frozen targets SHA-256 `bfbf5ab259043e75671326f96e057346b1838068c71bcb05fb1b562c4e9e62d0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchObserverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro successorBranchIntro zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename outputTransport successorValue valueUnique)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralLeastOnObserverProof (exact_OpenLiteralSelectedObserverOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneWrappedJoinedScratchObserverTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem addressTermRename {β : Type} (ctx ty raw : OTerm α) (j : α → β) :
    (addressTerm ctx ty raw).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j) := by
  simp only [addressTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

private theorem constructorShape (raw : OTerm α)
    (seen : D B Γ (unary (header 4 2) (suc z) raw) ∨ D B Γ (unary (header 5 5) (suc z) raw)) :
    D B Γ (unary constructorRawShape (suc z) raw) := by
  let N := header 5 5
  let O := header 4 2
  let xs : Fin 1 → OTerm α := ![raw]
  rcases seen with ordinary | numbered
  · let test := unary N (suc z) raw
    apply formulaCases test _
    · exact successorBranchIntro (normalize N) (normalize O) (constantOne 1)
        (suc z) z xs (normalizeAccept N xs ⟨.hypothesis List.mem_cons_self⟩) (oneConstantValue xs)
    · exact zeroBranchIntro (normalize N) (normalize O) (constantOne 1)
        (suc z) xs (normalizeReject N xs ⟨.hypothesis List.mem_cons_self⟩)
        (normalizeAccept O xs (withHyp ordinary test.not))
  · exact successorBranchIntro (normalize N) (normalize O) (constantOne 1)
      (suc z) z xs (normalizeAccept N xs numbered) (oneConstantValue xs)

private theorem retapeScratch (i : Program 1) (G : Program 3) (types : List Nat) (extras : Bool)
    (ctx ty raw bag : OTerm α) :
    D B Γ (unary (scratchBag i G types extras) bag (addressTerm ctx ty raw)) ↔
      D B Γ (programGraph (scratchAtTape i G types extras) bag ![ctx,ty,raw]) := by
  let P := scratchBag i G types extras
  let x := addressTerm ctx ty raw
  let xs : Fin 3 → OTerm α := ![ctx,ty,raw]
  have args (j : Fin 1) : D B Γ (programGraph addressEmitter (![x] j) xs) :=
    Fin.cases (addressGraph ctx ty raw) (fun k => Fin.elim0 k) j
  exact ⟨fun h => compositionValue P (fun _ : Fin 1 => addressEmitter) bag xs ![x] h args,
    fun h => compositionRecover P (fun _ : Fin 1 => addressEmitter) bag xs ![x] h args⟩

private theorem successorTape (P : Program 3) (xs : Fin 3 → OTerm α) (out : OTerm α)
    (h : D B Γ (programGraph P out xs)) :
    D B Γ (programGraph (.composition .succ (fun _ : Fin 1 => P)) (suc out) xs) :=
  compositionValue .succ (fun _ : Fin 1 => P) (suc out) xs ![out] (successorValue ![out])
    (fun j => Fin.cases h (fun k => Fin.elim0 k) j)

theorem exact_ConstructorScratchObserverIntro : ConstructorScratchObserverIntro := by
  intro i G types extras B α Γ ctx ty raw bag front atAddress
  let xs : Fin 3 → OTerm α := ![ctx,ty,raw]
  let test := constructorOnTape
  let reads := scratchAtTape i G types extras
  let checked : D B Γ (programGraph test (suc z) xs) := by
    apply compositionValue constructorRawShape (fun _ : Fin 1 => .projection 2) (suc z) xs ![raw]
      (constructorShape raw front)
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue 2 xs
  have saved := (retapeScratch i G types extras ctx ty raw bag).mp atAddress
  exact successorBranchIntro test (constantZero 3) (.composition .succ (fun _ : Fin 1 => reads))
    (suc bag) z xs checked (successorTape reads xs bag saved)

set_option maxHeartbeats 620000 in
theorem exact_ConstructorScratchObserverRead : ConstructorScratchObserverRead := by
  intro i G types extras B α Γ ctx ty raw bag stamp
  let P := scratchAtTape i G types extras
  let N : Program 3 := .composition .succ (fun _ : Fin 1 => P)
  let O := constructorScratchObserver i G types extras
  let Q := scratchBag i G types extras
  let goal := unary Q bag (addressTerm ctx ty raw)
  apply optionGraphCases constructorOnTape ![ctx,ty,raw] goal
  · intro β j Δ keep empty
    rw [tripleInputsRename] at empty
    have seen := renameInto stamp j Δ keep
    simp only [observe,programRename,tripleInputsRename,sucRelabel] at seen
    let xs : Fin 3 → OTerm β := ![ctx.relabel j,ty.relabel j,raw.relabel j]
    have bad := zeroBranchElim constructorOnTape (constantZero 3) N (suc (bag.relabel j)) xs empty seen
    obtain ⟨wrong⟩ := valueUnique (constantZero 3) (suc (bag.relabel j)) z xs bad (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply wrong)⟩
  · intro β j Δ n keep positive
    rw [tripleInputsRename] at positive
    simp only [goal,unaryRename,addressTermRename]
    let c := ctx.relabel j
    let t := ty.relabel j
    let a := raw.relabel j
    let bagHere := bag.relabel j
    let xs : Fin 3 → OTerm β := ![c,t,a]
    have seen := renameInto stamp j Δ keep
    simp only [observe,programRename,tripleInputsRename,sucRelabel] at seen
    have call := successorBranchElim constructorOnTape (constantZero 3) N (suc bagHere) n xs positive seen
    apply programCases P xs _
    intro γ k Θ found stay h
    simp only [xs,tripleInputsRename] at h
    simp only [unaryRename,addressTermRename]
    have stamped := renameInto call k Θ stay
    simp only [xs,programRename,tripleInputsRename,sucRelabel] at stamped
    let tape : Fin 3 → OTerm γ := ![c.relabel k,t.relabel k,a.relabel k]
    have calculated := successorTape P tape found h
    have equal := valueUnique N (suc found) (suc (bagHere.relabel k)) tape calculated stamped
    have exactRead := outputTransport P found (bagHere.relabel k) tape (equal.map cancelSuc) h
    exact (retapeScratch i G types extras (c.relabel k) (t.relabel k) (a.relabel k) (bagHere.relabel k)).mpr exactRead

theorem exact_SelectedScratchStableOfObserver : SelectedScratchStableOfObserver := by
  intro i Q C Base s types E L stable extras B α Γ ctx ty seed selected bag front least original
  let G := guardedChildLeast Q L
  let O := constructorScratchObserver i G types extras
  have before := exact_ConstructorScratchObserverIntro i G types extras B α Γ ctx ty seed bag front original
  have primitive := exact_FilteredLeastProjection C Base s B α Γ ctx ty seed selected least
  have after := exact_OpenLiteralSelectedObserverOn C E s O (stable extras)
    ctx ty seed selected (suc bag) primitive before
  exact exact_ConstructorScratchObserverRead i G types extras B α Γ ctx ty selected bag after

#print axioms exact_ConstructorScratchObserverIntro
#print axioms exact_ConstructorScratchObserverRead
#print axioms exact_SelectedScratchStableOfObserver

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchObserverProofV1
