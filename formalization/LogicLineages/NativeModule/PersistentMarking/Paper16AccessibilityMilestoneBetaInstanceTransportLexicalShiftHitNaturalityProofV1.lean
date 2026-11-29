module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftGapCompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalAdditionLawsProof (associativity congAddLeft)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftGapCompositionProofV1 (exact_OpenLexicalShiftGapComposition)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalShiftHitNaturality : OpenLexicalShiftHitNaturality := by
  intro F Decl TV HV B α Γ arg offset step binder low twice high H valid lower middle higher
  let V := lexicalInstanceSyntax F Decl TV HV
  let oldAmount := OrdinaryArithmetic.addTerm offset binder
  let newAmount := OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) binder
  let joined := OrdinaryArithmetic.addTerm oldAmount step
  have lo := (exact_OpenInstalledMatrixShiftReport V (exact_LexicalInstanceHeaders F Decl TV HV)
    B α Γ arg oldAmount (suc low) valid).mp lower
  have hi := (exact_OpenInstalledMatrixShiftReport V (exact_LexicalInstanceHeaders F Decl TV HV)
    B α Γ arg newAmount (suc high) valid).mp higher
  have reordered : Derivation B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn joined newAmount) :=
    trans (associativity offset binder step)
      (trans (congAddLeft offset (commutativity binder step)) (symm (associativity offset step binder)))
  have expected := inputsTransport matrixShiftValue (suc high) ![newAmount,z,arg] ![joined,z,arg]
    (fun i => Fin.cases ⟨symm reordered⟩ (Fin.cases ⟨refl z⟩
      (Fin.cases ⟨refl arg⟩ (fun k => Fin.elim0 k))) i) hi
  exact exact_OpenLexicalShiftGapComposition F Decl TV HV B α Γ arg oldAmount step binder low twice high
    valid (rightWeakAdd offset binder) lo middle expected

#print axioms exact_OpenLexicalShiftHitNaturality

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityProofV1
