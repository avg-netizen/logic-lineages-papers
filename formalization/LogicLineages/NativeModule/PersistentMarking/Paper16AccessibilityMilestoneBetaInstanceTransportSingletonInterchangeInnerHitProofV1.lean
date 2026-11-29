module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonNaturalityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addZero)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
  (exact_OpenLexicalShiftCases exact_OpenLexicalShiftNeutralAtZero)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1 (SingletonInterchangeRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
  (exact_SingletonObservedEq exact_SingletonObservedRetape exact_SingletonObservedTwoPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonNaturalityProofV1 (exact_OpenLexicalShiftSingletonNaturality)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem asPass (bound : Program 3) (input cutoff raw out : OTerm α)
    (held : D B Γ (matrixColumnReport true bound input cutoff raw out)) :
    D B Γ (matrixPass true bound input cutoff z raw out) :=
  inputsTransport (singletonMatrixValue bound) (suc out) ![input,cutoff,raw]
    ![input,OrdinaryArithmetic.addTerm cutoff z,raw]
    (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨symm (addZero cutoff)⟩
      (Fin.cases ⟨refl raw⟩ (fun k => Fin.elim0 k))) i) held

private theorem compareShifts (F Decl TV HV : Program 1)
    (outside inside mapped offset binder ty first left second right shifted shiftedMapped : OTerm α)
    (outsideOK : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) outside))
    (insideOK : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) inside))
    (mappedOK : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) mapped))
    (mappedRun : D B Γ (matrixColumnReport true (boundInstance (lexicalInstanceShift F Decl TV HV)) outside offset inside mapped))
    (actual : SingletonInterchangeRuns (lexicalInstanceShift F Decl TV HV) B Γ outside inside mapped
      (OrdinaryArithmetic.addTerm offset binder) (suc (OrdinaryArithmetic.addTerm offset binder)) binder
      (namedTerm 1 ty binder) first left second right)
    (insideShift : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc shifted) ![inside,binder]))
    (mappedShift : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc shiftedMapped) ![mapped,binder])) :
    D B Γ (eqn left right) := by
  let H := lexicalInstanceShift F Decl TV HV
  let raw := namedTerm 1 ty binder
  let amount := OrdinaryArithmetic.addTerm offset binder
  have inner := exact_MatrixValueAtBound (boundInstance H) B α Γ inside binder ty binder shifted
    ((exact_OpenLexicalSingletonRuns H B α Γ inside binder ty binder).2.2 shifted ⟨refl binder⟩ insideShift
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B α Γ inside binder shifted insideOK insideShift))
  have keep := exact_MatrixValueAtBound (boundInstance H) B α Γ outside (suc amount) ty binder raw
    ((exact_OpenLexicalSingletonRuns H B α Γ outside (suc amount) ty binder).1 (rightWeakAdd offset binder))
  have mappedHit := exact_MatrixValueAtBound (boundInstance H) B α Γ mapped binder ty binder shiftedMapped
    ((exact_OpenLexicalSingletonRuns H B α Γ mapped binder ty binder).2.2 shiftedMapped ⟨refl binder⟩ mappedShift
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B α Γ mapped binder shiftedMapped mappedOK mappedShift))
  have firstEq := exact_SingletonObservedEq H inside binder raw first shifted actual.inner inner
  have leftRun := exact_SingletonObservedRetape H outside amount first shifted left firstEq actual.outsideAfter
  have physicalInside := (exact_OpenInstalledMatrixShiftReport (lexicalInstanceSyntax F Decl TV HV)
    (exact_LexicalInstanceHeaders F Decl TV HV) B α Γ inside binder (suc shifted) insideOK).mp insideShift
  have physicalMapped := (exact_OpenInstalledMatrixShiftReport (lexicalInstanceSyntax F Decl TV HV)
    (exact_LexicalInstanceHeaders F Decl TV HV) B α Γ mapped binder (suc shiftedMapped) mappedOK).mp mappedShift
  obtain ⟨leftEq⟩ := exact_OpenLexicalShiftSingletonNaturality F Decl TV HV true B α Γ inside outside offset binder z
    shifted left mapped shiftedMapped outsideOK
    ⟨asPass matrixShiftBound binder z inside shifted physicalInside,
      asPass (boundInstance H) outside amount shifted left leftRun,
      asPass (boundInstance H) outside offset inside mapped mappedRun,
      asPass matrixShiftBound binder z mapped shiftedMapped physicalMapped⟩
  obtain ⟨rightEq⟩ := exact_SingletonObservedTwoPass H outside mapped (suc amount) binder raw second right raw shiftedMapped
    actual.outsideBefore actual.mappedAfter keep mappedHit
  exact ⟨trans leftEq (symm rightEq)⟩

private theorem renameRuns {β : Type} (H : Program 2)
    (outside inside mapped offset binder ty first left second right : OTerm α)
    (actual : SingletonInterchangeRuns H B Γ outside inside mapped (OrdinaryArithmetic.addTerm offset binder)
      (suc (OrdinaryArithmetic.addTerm offset binder)) binder (namedTerm 1 ty binder) first left second right)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    SingletonInterchangeRuns H B Δ (outside.relabel j) (inside.relabel j) (mapped.relabel j)
      (OrdinaryArithmetic.addTerm (offset.relabel j) (binder.relabel j))
      (suc (OrdinaryArithmetic.addTerm (offset.relabel j) (binder.relabel j))) (binder.relabel j)
      (namedTerm 1 (ty.relabel j) (binder.relabel j))
      (first.relabel j) (left.relabel j) (second.relabel j) (right.relabel j) := by
  constructor
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.inner j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.outsideAfter j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.outsideBefore j Δ keep
  · simpa only [matrixColumnReportRename,namedRename,addRelabel,sucRelabel] using renameInto actual.mappedAfter j Δ keep

theorem exact_OpenLexicalSingletonInterchangeInnerHit : OpenLexicalSingletonInterchangeInnerHit := by
  intro F Decl TV HV B α Γ outside inside mapped offset binder ty first left second right V H outsideOK insideOK mappedOK mappedRun actual
  let goal := eqn left right
  apply exact_OpenLexicalShiftCases F Decl TV HV B α Γ inside binder goal insideOK
  intro β j Δ shifted keep insideShift
  have mappedJ := renameInto mappedOK j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at mappedJ
  apply exact_OpenLexicalShiftCases F Decl TV HV B β Δ (mapped.relabel j) (binder.relabel j) (goal.relabel j) mappedJ
  intro γ k Θ shiftedMapped stay mappedShift
  let n := k ∘ j
  have keepN : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have a := renameInto outsideOK n Θ keepN
  have b := renameInto insideOK n Θ keepN
  have m := renameInto mappedOK n Θ keepN
  simp only [unaryRename,sucRelabel,zRelabel] at a b m
  have run := renameInto mappedRun n Θ keepN
  simp only [matrixColumnReportRename] at run
  have shift := renameInto insideShift k Θ stay
  simp only [programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] at shift
  have result := compareShifts F Decl TV HV (outside.relabel n) (inside.relabel n) (mapped.relabel n)
    (offset.relabel n) (binder.relabel n) (ty.relabel n) (first.relabel n) (left.relabel n)
    (second.relabel n) (right.relabel n) (shifted.relabel k) shiftedMapped a b m run
    (renameRuns H outside inside mapped offset binder ty first left second right actual n Θ keepN) shift
    (by simpa only [n,Term.relabel_relabel] using mappedShift)
  simpa only [n,goal,formulaRelabelComposition,eqnRelabel,Term.relabel_relabel] using result

#print axioms exact_OpenLexicalSingletonInterchangeInnerHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeInnerHitProofV1
