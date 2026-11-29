module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPositiveBooleanProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredEnrichedLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedAuxEdgeCasesOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Same installed typed memo observation at frozen target SHA-256
`de13eb3e6c5f0b20865ddf76c97a346cb9bc7be5371bf32c69726fd7f3ed97d6`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue headTransport valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxMeasureMemoTargets (selectedMeasure)
open NumberedWindowInternalAuxMeasureStepTargets (measureUpdate)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalCoverSelectedGrammarOptionTargets (selectedGrammarOption)
open NumberedWindowInternalFactoredCoverTargets (factoredCover)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (unaryObserver exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase biAuxBaseOn)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralEdgeObserversProof (exact_OpenInstalledObserver)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPositiveBooleanProof (exact_OpenPositiveAuxShape)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves observe)
open NumberedWindowInternalLiteralRoundObserverSyntaxProof (observeRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalLiteralStrictMeasuredEnrichedLiftProof (exact_OpenObserverSuiteBase)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (selectedBiAuxExchange)
open NumberedWindowInternalLiteralTypedAuxEdgeCasesOpenProof (exact_OpenAuxShapeCases)
open NumberedWindowInternalLiteralTypedAuxEdgeSlotsProof (AuxRow)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoBase)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalMeasuredExchangeThinDefinitions (measuredExchange compareMeasurements)
open NumberedWindowInternalMeasuredPairedGuardedThinNumericProof (pairedExchange swapExchange)
open NumberedWindowInternalSparseCoverGuardedExchangeTargets (guardedExchange compareOptions)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseScalarEdge (edge4 exchangeCall sourceWindow targetWindow)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundStamp boundObserver)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront notBoundAt)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeProofV1 (exact_OpenRawMemoNonAuxiliary)
open Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem leftConj {n : Nat} (p q : Program n) (xs : Fin n → OTerm α)
    (held : G B Γ (conjunction p q) (suc z) xs) : G B Γ p (suc z) xs := by
  obtain ⟨both⟩ := conjunctionRecover p q xs held
  exact ⟨Derivation.conjunctionLeft both⟩

private theorem forgetMeasures (s : Settings) (X : Program 2) (V TV baseM : Program 1)
    (q r : OTerm α) (held : G B Γ (selectedBiAuxExchange s X V TV baseM) (suc z) ![q,r]) :
    G B Γ (biAuxRawMemo X (unitAuxSyntax V TV)) (suc z) ![q,r] := by
  let Va := unitAuxSyntax V TV
  let M := selectedMeasure (measureUpdate baseM chosenCombine)
  let C := factoredCover Va M selectedGrammarOption
  let Memo := biAuxRawMemo X Va
  let Moved := measuredExchange M Memo
  let xs : Fin 2 → OTerm α := ![q,r]
  have pair := leftConj (pairedExchange Moved) (compareOptions C s) xs held
  have directed := leftConj Moved (swapExchange Moved) xs pair
  exact leftConj Memo (compareMeasurements M) xs directed

private theorem originalExchange (X : Program 2) (W : Program 3) (ctx ty q r : OTerm α)
    (held : Nonempty (Derivation B Γ (acceptEdge (edge4 X W) ctx ty q r))) :
    G B Γ X (suc z) ![q,r] := by
  let xs : Fin 4 → OTerm α := ![ctx,ty,q,r]
  have branch := leftConj (exchangeCall X) (conjunction (sourceWindow W) (targetWindow W)) xs held
  apply compositionRecover X ![.projection 2,.projection 3] (suc z) xs ![q,r] branch
  intro i
  exact Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs) (fun j => Fin.elim0 j)) i

private theorem testGivesRawZero (i : Fin 2) (q r : OTerm α)
    (held : G B Γ (notBoundAt i) (suc z) ![q,r]) :
    Nonempty (Derivation B Γ (unary boundShape z ((![q,r] : Fin 2 → OTerm α) i))) := by
  let xs : Fin 2 → OTerm α := ![q,r]
  apply optionGraphCases boundShape ![xs i] (unary boundShape z (xs i))
  · intro β j Δ _ zero
    simp only [unaryRename,zRelabel]
    rwa [inputsRename] at zero
  · intro β j Δ v keep positive
    simp only [unaryRename,zRelabel]
    rw [inputsRename] at positive
    let tape : Fin 2 → OTerm β := ![q.relabel j,r.relabel j]
    have guarded := renameInto held j Δ keep
    simp only [ID1Completion.InternalControlGraphSupportProof.programRename,binaryInputsRename,sucRelabel,zRelabel] at guarded
    have selected : G B Δ (seedInput boundShape i) (suc v) tape := by
      have same : (xs i).relabel j = tape i := by
        exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
      rw [same] at positive
      apply compositionValue boundShape (fun _ : Fin 1 => .projection i) (suc v) tape ![tape i] positive
      intro k
      obtain rfl := Fin.eq_zero k
      exact projectionValue i tape
    have picked := successorBranchElim (seedInput boundShape i) (constantOne 2) (constantZero 2)
      (suc z) v tape selected guarded
    exact (valueUnique (constantZero 2) (suc z) z tape picked (constantZeroValue tape)).map
      (fun he => Derivation.explosion (sucNeZeroApply he))

private theorem bothRejected (X : Program 2) (q r : OTerm α)
    (held : G B Γ (boundEdgeFront X) (suc z) ![q,r]) :
    Nonempty (Derivation B Γ (unary boundShape z q)) ∧
      Nonempty (Derivation B Γ (unary boundShape z r)) := by
  let xs : Fin 2 → OTerm α := ![q,r]
  obtain ⟨parts⟩ := conjunctionRecover X (conjunction (notBoundAt 0) (notBoundAt 1)) xs held
  obtain ⟨bits⟩ := conjunctionRecover (notBoundAt 0) (notBoundAt 1) xs ⟨Derivation.conjunctionRight parts⟩
  exact ⟨testGivesRawZero 0 q r ⟨Derivation.conjunctionLeft bits⟩,
    testGivesRawZero 1 q r ⟨Derivation.conjunctionRight bits⟩⟩

private theorem auxRejectsBound (q : OTerm α)
    (shape : Nonempty (Derivation B Γ (unary termShape (suc z) q))) :
    Nonempty (Derivation B Γ (unary boundShape z q)) := by
  apply exact_OpenAuxShapeCases q _ shape
  intro β j Δ p _ packed
  simp only [unaryRename,zRelabel]
  let known : Nonempty (Derivation B Δ (unary boundShape z p.term)) :=
    exact_OpenLiteralOtherTag 1 6 2 [p.dom,p.cod,p.fn,p.arg] (by decide)
  exact headTransport boundShape z p.term (q.relabel j) Fin.elim0 (packed.map symm) known

private theorem keepZeroStamp (ctx ty q r v : OTerm α)
    (qZero : Nonempty (Derivation B Γ (unary boundShape z q)))
    (rZero : Nonempty (Derivation B Γ (unary boundShape z r)))
    (held : Nonempty (Derivation B Γ (observe boundObserver ctx ty q v))) :
    Nonempty (Derivation B Γ (observe boundObserver ctx ty r v)) := by
  have left : G B Γ boundStamp z ![q] := zeroBranchIntro boundShape (constantZero 1) .succ z ![q]
    qZero (constantZeroValue ![q])
  have right : G B Γ boundStamp z ![r] := zeroBranchIntro boundShape (constantZero 1) .succ z ![r]
    rZero (constantZeroValue ![r])
  have left' := exact_OpenUnaryObserverElim boundStamp ctx ty q v held
  have same := valueUnique boundStamp z v ![q] left left'
  exact exact_OpenUnaryObserverIntro boundStamp ctx ty r v (outputTransport boundStamp z v ![r] same right)

theorem exact_SelectedMemoPreservesBound : SelectedMemoPreservesBound := by
  intro s X base T V TV baseM Base B α Γ ctx ty q r v held seen
  let W := joinedAuxiliaryWindow s base T V TV baseM
  let rawX := selectedBiAuxExchange s (boundEdgeFront X) V TV baseM
  let plain := edge4 rawX W
  have baseArc := exact_OpenDualContextMemoBase Base (typedMemoStage Base) B α Γ ctx ty q r held
  apply optionGraphCases termShape ![q] _
  · intro β j Δ keep negative
    rw [observeRename]
    rw [inputsRename] at negative
    have edge := renameInto baseArc j Δ keep
    rw [NumberedWindowInternalLiteralEnrichedEdgeReversalProof.edgeRename] at edge
    have observation := renameInto seen j Δ keep
    rw [observeRename] at observation
    let c := ctx.relabel j
    let t := ty.relabel j
    let a := q.relabel j
    let b := r.relabel j
    let value := v.relabel j
    have projected := exact_OpenObserverSuiteBase plain childGuardObservers c t a b edge
    have raw := forgetMeasures s (boundEdgeFront X) V TV baseM a b
      (originalExchange rawX W c t a b projected)
    have original := exact_OpenRawMemoNonAuxiliary (boundEdgeFront X) (unitAuxSyntax V TV) B β Δ a b negative raw
    obtain ⟨atA,atB⟩ := bothRejected X a b original
    exact keepZeroStamp c t a b value atA atB observation
  · intro β j Δ event keep positive
    rw [observeRename]
    rw [inputsRename] at positive
    have edge := renameInto baseArc j Δ keep
    rw [NumberedWindowInternalLiteralEnrichedEdgeReversalProof.edgeRename] at edge
    have observation := renameInto seen j Δ keep
    rw [observeRename] at observation
    let c := ctx.relabel j
    let t := ty.relabel j
    let a := q.relabel j
    let b := r.relabel j
    let value := v.relabel j
    have shapeA := exact_OpenPositiveAuxShape a event positive
    have follows := exact_OpenInstalledObserver plain childGuardObservers (unaryObserver termShape) (by simp [childGuardObservers])
    have shapeB := exact_OpenUnaryObserverElim termShape c t b (suc z)
      (follows B β Δ c t a b (suc z) edge (exact_OpenUnaryObserverIntro termShape c t a (suc z) shapeA))
    exact keepZeroStamp c t a b value (auxRejectsBound a shapeA) (auxRejectsBound b shapeB) observation

#print axioms exact_SelectedMemoPreservesBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoProofV1
