module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonNaturalityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `4878b57212fe8e2a41e64b194bedf4226cfeead6c106c5599e91acc60b02c5d6`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc addZero addSucc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonNaturalityProofV1 (exact_OpenLexicalShiftSingletonNaturality)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem columnDepth (term : Bool) (P : Program 3) (input depth d raw out : OTerm α)
    (same : D B Γ (eqn depth d))
    (h : D B Γ (matrixColumnReport term P input depth raw out)) :
    D B Γ (matrixColumnReport term P input d raw out) := by
  have tape : ∀ i : Fin 3, D B Γ (eqn ((![input,depth,raw] : Fin 3 → OTerm α) i)
      ((![input,d,raw] : Fin 3 → OTerm α) i)) :=
    fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (Fin.cases ⟨refl _⟩ (fun k => Fin.elim0 k))) i
  cases term
  · exact inputsTransport (matrixArgumentValue P) out ![input,depth,raw] ![input,d,raw] tape h
  · exact inputsTransport (singletonMatrixValue P) (suc out) ![input,depth,raw] ![input,d,raw] tape h

theorem exact_OpenFAbsMatrixShiftReplay : OpenFAbsMatrixShiftReplay := by
  intro F Decl TV HV term B α Γ raw input depth shifted shiftedImage image imageShifted H M
    valid lift mapped liftedLater mapLifted
  let n := suc (z : OTerm α)
  let add : OTerm α → OTerm α → OTerm α := OrdinaryArithmetic.addTerm
  have edge : D B Γ (eqn z (add z z)) := ⟨symm (addZero z)⟩
  have here : D B Γ (eqn depth (add depth z)) := ⟨symm (addZero depth)⟩
  have inside : D B Γ (eqn (suc depth) (add (add depth n) z)) :=
    ⟨symm (trans (addZero (add depth n)) (trans (addSucc depth z) (congSuc (addZero depth))))⟩
  exact exact_OpenLexicalShiftSingletonNaturality F Decl TV HV term B α Γ raw input depth n z
    shifted shiftedImage image imageShifted valid
    ⟨columnDepth term matrixShiftBound n z _ raw shifted edge lift,
      columnDepth term M input (suc depth) _ shifted shiftedImage inside mapped,
      columnDepth term M input depth _ raw image here liftedLater,
      columnDepth term matrixShiftBound n z _ image imageShifted edge mapLifted⟩

#print axioms exact_OpenFAbsMatrixShiftReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftProofV1
