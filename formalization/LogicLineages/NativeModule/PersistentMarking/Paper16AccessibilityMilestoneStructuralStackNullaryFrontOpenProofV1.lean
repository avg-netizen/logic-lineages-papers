module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphValueProof

/-! Preserve the actual closed source call across two parsed contexts.
Frozen target SHA-256 `20167dae29c9a2712d393a47002273e6e3c19b8f50fd1bc51d8da9e1a4097b19`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalControlGraphValueProof (zeroTestZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem emptyAt (i : Nat) (raw : OTerm α)
    (read : Nonempty (Derivation B Γ (unary (field i) z raw))) :
    G B Γ (emptyField i) (suc z) ![raw] :=
  makeUnary zeroTest (field i) (suc z) raw z zeroTestZeroValue read

theorem exact_NullaryPhysicalHeads : NullaryPhysicalHeads := by
  intro B α Γ h ty id
  let first := ordinaryKey h z
  let second := numberedTerm h ty id z z
  have ordinaryTag : G B Γ (literal 1 4) (numeral 4) ![first] := literalGraph 4 ![first]
  have numberedTag : G B Γ (literal 1 5) (numeral 5) ![second] := literalGraph 5 ![second]
  obtain ⟨tag4,firstFields⟩ := packedNode (literal 1 4) (numeral 4) [h,z] ordinaryTag
  obtain ⟨tag5,secondFields⟩ := packedNode (literal 1 5) (numeral 5) [h,ty,id,z,z] numberedTag
  let arg := emptyField 1
  let arms := conjunction (emptyField 3) (emptyField 4)
  let numbered := conjunction (header 5 5) arms
  have left := emptyAt 3 second secondFields.2.2.2.1
  have right := emptyAt 4 second secondFields.2.2.2.2.1
  have pair := conjunctionAccept (emptyField 3) (emptyField 4) ![second] left right
  have both := conjunctionAccept (header 5 5) arms ![second] tag5 pair
  have off := exact_OpenLiteralOtherTag 4 5 2 [h,ty,id,z,z] (by decide) (B := B) (Γ := Γ)
  exact ⟨successorBranchIntro (header 4 2) numbered arg (suc z) z ![first] tag4
      (emptyAt 1 first firstFields.2.1),
    zeroBranchIntro (header 4 2) numbered arg (suc z) ![second] off both⟩

theorem exact_NullaryBaseAtParser : NullaryBaseAtParser := by
  intro base B α Γ ctx raw parsed out marked accepted
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let fs : Fin 2 → Program 2 := ![constantZero 2,.projection 1]
  let ys : Fin 2 → OTerm α := ![z,raw]
  let allowed := branch contextParsed (constantZero 2) (closedContextCall base)
  have test := liftRawReport nullaryHead ctx raw (suc z) marked
  have parse : G B Γ contextParsed (suc parsed) xs := by
    apply compositionValue parser (fun _ : Fin 1 => .projection 0) (suc parsed) xs ![ctx] accepted
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  have inputs (i : Fin 2) : G B Γ (fs i) (ys i) xs :=
    Fin.cases (constantZeroValue xs) (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i
  constructor
  · intro held
    have routed := successorBranchElim (onRaw nullaryHead) base allowed out z xs test held
    have closed := successorBranchElim contextParsed (constantZero 2) (closedContextCall base)
      out parsed xs parse routed
    exact compositionRecover base fs out xs ys closed inputs
  · intro held
    have closed := compositionValue base fs out xs ys held inputs
    have routed := successorBranchIntro contextParsed (constantZero 2) (closedContextCall base)
      out parsed xs parse closed
    exact successorBranchIntro (onRaw nullaryHead) base allowed out z xs test routed

#print axioms exact_NullaryPhysicalHeads
#print axioms exact_NullaryBaseAtParser

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontOpenProofV1
