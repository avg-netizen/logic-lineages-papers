module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem knownTag (k : Nat) (image rest : OTerm α)
    (equal : Derivation B Γ (eqn image (rawCons (numeral k) rest))) :
    D B Γ (unary cellHead (numeral k) image) := by
  obtain ⟨data⟩ := canonicalCell (body := B) (Γ := Γ) (numeral k) rest
  exact headTransport cellHead (numeral k) (rawCons (numeral k) rest) image Fin.elim0
    ⟨symm equal⟩ ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight data)⟩

theorem exact_ConstructorMatrixOrdinaryImage : ConstructorMatrixOrdinaryImage := by
  intro P B α Γ input depth head base image goal reported use
  let A := matrixArgumentValue P
  apply programCases A ![input,depth,base] goal
  intro β j Δ bs keep args
  simp only [tripleInputsRename] at args
  have previous := renameInto reported j Δ keep
  simp only [graph3Rename,sucRelabel,namedRename] at previous
  let raw := namedTerm 4 (head.relabel j) (base.relabel j)
  let actual := namedTerm 4 (head.relabel j) bs
  have witness := exact_MatrixProjectedOrdinary P B β Δ (input.relabel j) (depth.relabel j)
    (head.relabel j) (base.relabel j) bs args
  obtain ⟨eq⟩ := valueUnique (singletonMatrixValue P) (suc (image.relabel j)) (suc actual)
    ![input.relabel j,depth.relabel j,raw] previous witness
  have same := cancelSuc eq
  exact use β j Δ bs keep args ⟨same⟩ (knownTag 4 (image.relabel j) (packedBody [head.relabel j,bs]) same)

theorem exact_ConstructorMatrixNumberedImage : ConstructorMatrixNumberedImage := by
  intro P B α Γ input depth head ty label base extras image goal reported use
  let A := matrixArgumentValue P
  apply programCases A ![input,depth,base] goal
  intro β j Δ bs keep args
  simp only [tripleInputsRename] at args
  change D B Δ (graph3 A bs (input.relabel j) (depth.relabel j) (base.relabel j)) at args
  apply programCases A ![input.relabel j,depth.relabel j,extras.relabel j] (goal.relabel j)
  intro γ k Θ es stay rhs
  let m := k ∘ j
  have scope (q : Formula α) (mem : q ∈ Γ) : q.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep q mem)
  have left := renameInto args k Θ stay
  simp only [graph3Rename,Term.relabel_relabel] at left
  simp only [tripleInputsRename,Term.relabel_relabel] at rhs
  have previous := renameInto reported m Θ scope
  simp only [graph3Rename,sucRelabel,numberedRename] at previous
  let raw := numberedTerm (head.relabel m) (ty.relabel m) (label.relabel m) (base.relabel m) (extras.relabel m)
  let actual := numberedTerm (head.relabel m) (ty.relabel m) (label.relabel m) (bs.relabel k) es
  have witness := exact_MatrixProjectedNumbered P B γ Θ (input.relabel m) (depth.relabel m)
    (head.relabel m) (ty.relabel m) (label.relabel m) (base.relabel m) (extras.relabel m)
    (bs.relabel k) es left rhs
  obtain ⟨eq⟩ := valueUnique (singletonMatrixValue P) (suc (image.relabel m)) (suc actual)
    ![input.relabel m,depth.relabel m,raw] previous witness
  have same := cancelSuc eq
  let rest := packedBody [head.relabel m,ty.relabel m,label.relabel m,bs.relabel k,es]
  rw [formulaRelabelComposition]
  exact use γ m Θ (bs.relabel k) es scope left rhs ⟨same⟩ (knownTag 5 (image.relabel m) rest same)

#print axioms exact_ConstructorMatrixOrdinaryImage
#print axioms exact_ConstructorMatrixNumberedImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMatrixHeadProofV1
