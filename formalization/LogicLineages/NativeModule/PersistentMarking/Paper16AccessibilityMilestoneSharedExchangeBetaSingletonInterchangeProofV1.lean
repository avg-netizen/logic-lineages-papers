module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add leftZero leftSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (interchangeColumn matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeScopeProofV1 (exact_InterchangeBoundIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1 (exact_MatrixInterchange)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (exact_InterchangeRowCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1 (SingletonInterchangeRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonRegionProofV1 (exact_OpenLexicalSingletonRegionCompare)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveDepth (M : Program 3) (a d e raw out : OTerm α) (same : D B Γ (eqn d e))
    (seen : D B Γ (matrixColumnReport true M a d raw out)) : D B Γ (matrixColumnReport true M a e raw out) :=
  inputsTransport (singletonMatrixValue M) (suc out) ![a,d,raw] ![a,e,raw]
    (fun i => Fin.cases ⟨refl a⟩ (Fin.cases same (Fin.cases ⟨refl raw⟩ (fun n => Fin.elim0 n))) i) seen

set_option maxHeartbeats 360000 in
theorem exact_OpenLexicalSingletonTwoOrderBound : OpenLexicalSingletonTwoOrderBound := by
  intro F Decl TV HV B α Γ outside inside mapped offset V M aOK bOK mOK argument
  refine exact_InterchangeBoundIntro M M M M inside outside outside mapped z offset (suc offset) z ?_
  intro β j Δ vs keep
  let a := outside.relabel j
  let b := inside.relabel j
  let m := mapped.relabel j
  let o := offset.relabel j
  let ty := vs 0
  let index := vs 1
  let depth := vs 2
  let first := vs 3
  let left := vs 4
  let second := vs 5
  let right := vs 6
  let raw := boundTerm ty index
  let low := add o depth
  let P := (matrixPass true M b z depth raw first ⊓ matrixPass true M a o depth first left) ⊓
    (matrixPass true M a (suc o) depth raw second ⊓ matrixPass true M m z depth second right)
  change D B Δ ((interchangeColumn true M M M M raw b a a m
    ((z : OTerm α).relabel j) o ((suc offset).relabel j) ((z : OTerm α).relabel j)
    depth first left second right))
  simp only [zRelabel,sucRelabel,interchangeColumn]
  change D B Δ (P.imp (eqn left right))
  apply Nonempty.map Derivation.implicationIntroduction
  let Θ := P :: Δ
  have seen : D B Θ P := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have liftedScope (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel j ∈ Θ :=
    List.mem_cons_of_mem _ (keep _ mem)
  have validA : D B Θ (unary V (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto aOK j Θ liftedScope
  have validB : D B Θ (unary V (suc z) b) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto bOK j Θ liftedScope
  have validM : D B Θ (unary V (suc z) m) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto mOK j Θ liftedScope
  have linked : D B Θ (matrixColumnReport true M a o b m) := by
    simpa only [matrixColumnReportRename] using renameInto argument j Θ liftedScope
  let H := lexicalInstanceShift F Decl TV HV
  have observed : SingletonInterchangeRuns H B Θ a b m low (suc low) depth raw first left second right :=
    ⟨moveDepth M b (add z depth) depth raw first ⟨leftZero depth⟩ (andL (andL seen)),
      andR (andL seen),
      moveDepth M a (add (suc o) depth) (suc low) raw second ⟨leftSuccessor o depth⟩ (andL (andR seen)),
      moveDepth M m (add z depth) depth second right ⟨leftZero depth⟩ (andR (andR seen))⟩
  exact exact_OpenLexicalSingletonRegionCompare F Decl TV HV B β Θ a b m o depth ty index first left second right
    validA validB validM linked observed

theorem exact_OpenLexicalSingletonTwoOrderMatrix : OpenLexicalSingletonTwoOrderMatrix := by
  intro F Decl TV HV term B α Γ raw outside inside mapped offset binder first left second right V M
    validA validB validM linked actual
  have policy := exact_OpenLexicalSingletonTwoOrderBound F Decl TV HV B α Γ outside inside mapped offset
    validA validB validM linked
  exact exact_InterchangeRowCompare term M M M M raw inside outside outside mapped z offset (suc offset) z
    binder first left second right (exact_MatrixInterchange M M M M B α Γ raw) policy actual

#print axioms exact_OpenLexicalSingletonTwoOrderBound
#print axioms exact_OpenLexicalSingletonTwoOrderMatrix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeProofV1
