module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFunctionGuardFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceStampProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralFunctionGuardFieldsProof (moveBit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit fAbsLabel)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenFAbsPositiveSourceStamp : OpenFAbsPositiveSourceStamp := by
  intro B α Γ q w r label goal positive prior use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  apply optionGraphCases (frameSlot 2 0) xs goal
  · intro β j Δ keep zero
    let tape : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
    simp only [xs,tripleInputsRename] at zero
    have guard := moveBit (nonzeroBit (frameSlot 2 0)) q w r j Δ keep positive
    have rejected := zeroBranchElim (frameSlot 2 0) (constantZero 3) (literal 3 1) (suc z) tape zero guard
    exact (valueUnique (constantZero 3) (suc z) z tape rejected (constantZeroValue tape)).map
      (fun e => Derivation.explosion (sucNeZeroApply e))
  · intro β j Δ lower keep stamp
    let tape : Fin 3 → OTerm β := ![q.relabel j,w.relabel j,r.relabel j]
    simp only [xs,tripleInputsRename] at stamp
    have known := renameInto prior j Δ keep
    simp only [programRename,tripleInputsRename] at known
    have seen : D B Δ (programGraph predOne (label.relabel j) ![suc lower]) := by
      apply compositionRecover predOne (Fin.cons (frameSlot 2 0) Fin.elim0) (label.relabel j)
        tape ![suc lower] known
      intro i
      obtain rfl := Fin.eq_zero i
      exact stamp
    have expected : D B Δ (programGraph predOne lower ![suc lower]) := by
      rw [exact_DispatchControlAST.2.2.1]
      exact predecessorSuccessor lower
    have same := (valueUnique predOne lower (label.relabel j) ![suc lower] expected seen).map congSuc
    exact use β j Δ keep (outputTransport (frameSlot 2 0) (suc lower) (suc (label.relabel j)) tape same stamp)

#print axioms exact_OpenFAbsPositiveSourceStamp

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceStampProofV1
