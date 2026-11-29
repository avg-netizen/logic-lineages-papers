module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectPhysicalReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierDefinitions
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Recover the two equations at the actual substitution consumer from its
accepted application and its genuine direct edge. Frozen target SHA-256
`c9e446a09140576bd39e5b30ce0222727322c0f3a9c4bbca13e03aa438424644`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawCodomain)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralAtomicAddressReportProof (alignSource rebuildAddress renameAddress)
open NumberedWindowInternalLiteralDirectPhysicalReportProof (exact_OpenDirectPhysicalReportCases)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalNeutralFactsTargets (direct)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (edgeRename')
open Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesTargetsV1
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readOperands (x u ctx result dom cod fn arg : OTerm α)
    (held : D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg)) :
    D B Γ (programGraph rawContext ctx ![x]) ∧
      D B Γ (programGraph rawCodomain cod ![x]) := by
  obtain ⟨node⟩ := held
  let afterLeftGood := Derivation.conjunctionRight node
  let afterRightGood := Derivation.conjunctionRight afterLeftGood
  let afterArrowGood := Derivation.conjunctionRight afterRightGood
  let afterLeftFields := Derivation.conjunctionRight afterArrowGood
  let afterRightFields := Derivation.conjunctionRight afterLeftFields
  exact ⟨⟨Derivation.conjunctionLeft (Derivation.conjunctionLeft afterArrowGood)⟩,
    ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft afterRightFields)⟩⟩

theorem exact_OpenApplicationDirectTargetCoordinates : OpenApplicationDirectTargetCoordinates := by
  intro S K W A c α Γ x u t y ctx result dom cod fn arg sc st after app step parsed supplied
  let B := sourceBody A.presentation c
  let goal := eqn sc ctx ⊓ eqn st cod
  have accepted : D B Γ (programGraph (windowApp A) (suc z) ![x,u,t]) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact app
  change D B Γ goal
  apply exact_OpenLiteralApplicationRows A.scalar A.least x u t goal accepted
  intro β j Δ atCtx atResult atDom atCod atFn atArg chosen keep _ _ physical _ emitted
  let x' := x.relabel j
  let u' := u.relabel j
  let t' := t.relabel j
  let y' := y.relabel j
  have old := renameInto parsed j Δ keep
  simp only [inputsRename] at old
  obtain ⟨seenCtx,seenCod⟩ := readOperands x' u' (ctx.relabel j) (result.relabel j)
    (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j) old
  obtain ⟨actualCtx,actualCod⟩ := readOperands x' u' atCtx atResult atDom atCod atFn atArg physical
  have ctxEqual := valueUnique rawContext atCtx (ctx.relabel j) ![x'] actualCtx seenCtx
  have codEqual := valueUnique rawCodomain atCod (cod.relabel j) ![x'] actualCod seenCod
  have originalDirect := renameInto step j Δ keep
  have userField := renameInto supplied j Δ keep
  simp only [direct,edgeRename'] at originalDirect
  simp only [addressReportRename] at userField
  apply exact_OpenDirectPhysicalReportCases A.scalar A.contextGuard A.typeGuard
    (NumberedWindowInternalLiteralHopCarrier.rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least)
    A.least c t' y' (goal.relabel j) originalDirect
  intro γ k Ω witness hopCtx hopTy oldIndex newIndex stay source target _ _ _
  let newT := t'.relabel k
  let newY := y'.relabel k
  let sourceCtx := atCtx.relabel k
  let sourceCod := atCod.relabel k
  let sourceValue := chosen.relabel k
  let reportCtx := (sc.relabel j).relabel k
  let reportTy := (st.relabel j).relabel k
  let reportValue := (after.relabel j).relabel k
  have sourceShape := renameInto emitted k Ω stay
  have known := renameInto userField k Ω stay
  have eqCtx := renameInto ctxEqual k Ω stay
  have eqTy := renameInto codEqual k Ω stay
  simp only [eqnRelabel,renameAddress] at sourceShape
  simp only [addressReportRename] at known
  simp only [eqnRelabel] at eqCtx eqTy
  obtain ⟨⟨hopToCtx⟩,⟨hopToTy⟩,_⟩ :=
    alignSource newT sourceCtx sourceCod sourceValue hopCtx hopTy oldIndex sourceShape source
  have targetShape := rebuildAddress newY hopCtx hopTy newIndex hopCtx hopTy newIndex target
    ⟨refl _⟩ ⟨refl _⟩ ⟨refl _⟩
  obtain ⟨⟨reportToHop⟩,⟨typeToHop⟩,_⟩ :=
    alignSource newY hopCtx hopTy newIndex reportCtx reportTy reportValue targetShape known
  obtain ⟨agreeCtx⟩ := eqCtx
  obtain ⟨agreeTy⟩ := eqTy
  simp only [goal,conjunctionRename,eqnRelabel]
  exact ⟨.conjunctionIntroduction (trans reportToHop (trans hopToCtx agreeCtx))
    (trans typeToHop (trans hopToTy agreeTy))⟩

theorem exact_OpenConsumingBetaTargetCoordinates : OpenConsumingBetaTargetCoordinates := by
  intro S K W A c L₀ U α Γ x u t y ctx result dom cod fn arg sc st after q r d e f a bind body
    app step parsed row
  exact exact_OpenApplicationDirectTargetCoordinates S K W A c α Γ x u t y ctx result dom cod fn arg
    sc st after app step parsed row.targetAddress

#print axioms exact_OpenApplicationDirectTargetCoordinates
#print axioms exact_OpenConsumingBetaTargetCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesProofV1
