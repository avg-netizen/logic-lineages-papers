module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Actual accepted contexts expose the original parse and all-types fold.
Frozen target SHA-256 `6af284cc684f87cc8c9bba01e9395cc61d66e3a39e2f3c5d49588532e1108a8d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (takeUnary makeUnary unaryRename)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
  (typedContextGuard contextTypeFold parsedPredecessor)
open Paper16AccessibilityMilestoneStructuralStackTypedContextCasesTargetsV1

attribute [local irreducible] programGraph

theorem exact_TypedContextGuardCases : TypedContextGuardCases := by
  intro TV B α Γ ctx goal held use
  let fold := contextTypeFold TV
  let steps := applyUnary fold parsedPredecessor
  have accepted : Nonempty (Derivation B Γ (unary (typedContextGuard TV) (suc z) ctx)) := held
  apply optionGraphCases parser ![ctx] goal
  · intro β j Δ keep absent
    rw [unaryInputsRename] at absent
    have old := renameInto accepted j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at old
    let xs : Fin 1 → OTerm β := ![ctx.relabel j]
    have impossible := zeroBranchElim parser (constantZero 1) steps (suc z) xs absent old
    obtain ⟨bad⟩ := valueUnique (constantZero 1) (suc z) z xs impossible (constantZeroValue xs)
    exact ⟨.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ known keep parsed
    rw [unaryInputsRename] at parsed
    have old := renameInto accepted j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at old
    let c := ctx.relabel j
    have val := makeUnary predecessor parser known c (suc known) (predecessorSuccessor known) parsed
    have test := successorBranchElim parser (constantZero 1) steps (suc z) known ![c] parsed old
    exact use β j Δ known keep parsed (takeUnary fold parsedPredecessor (suc z) c known test val)

#print axioms exact_TypedContextGuardCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesProofV1
