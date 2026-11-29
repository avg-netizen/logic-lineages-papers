module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm addZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeProofV1 (exact_OpenLexicalSingletonTwoOrderMatrix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atZeroPass (M : Program 3) (input base raw out : OTerm α)
    (seen : D B Γ (matrixColumnReport true M input base raw out)) : D B Γ (matrixPass true M input base z raw out) :=
  inputsTransport (singletonMatrixValue M) (suc out) ![input,base,raw] ![input,OrdinaryArithmetic.addTerm base z,raw]
    (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨symm (addZero base)⟩
      (Fin.cases ⟨refl raw⟩ (fun n => Fin.elim0 n))) i) seen

theorem exact_OpenLexicalSingletonTwoOrderAtZero : OpenLexicalSingletonTwoOrderAtZero := by
  intro F Decl TV HV B α Γ raw outside inside mapped offset first left second right V M
    outsideOK insideOK mappedOK link r0 r1 r2 r3
  exact exact_OpenLexicalSingletonTwoOrderMatrix F Decl TV HV true B α Γ raw outside inside mapped offset z
    first left second right outsideOK insideOK mappedOK link
    ⟨atZeroPass M inside z raw first r0,atZeroPass M outside offset first left r1,
      atZeroPass M outside (suc offset) raw second r2,atZeroPass M mapped z second right r3⟩

#print axioms exact_OpenLexicalSingletonTwoOrderAtZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonZeroProofV1
