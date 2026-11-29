module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalApplicationValidityStackAppendListProof (consBackward)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountAppendCoreProof (appended)
open NumberedWindowInternalLiteralCountConsAgreementProof (singletonAppend)
open NumberedWindowInternalLiteralCountConsShiftProof (exact_LiteralConsShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1

attribute [local irreducible] programGraph

theorem exact_ScratchAdjacentConsSwap : ScratchAdjacentConsSwap := by
  intro B α Γ x y rest yt xt left right a b c d
  let goal := programGraph permutation (suc z) ![left,right]
  apply programCases consCode ![y,z] goal
  intro β j Δ single keep found
  simp only [binaryInputsRename,zRelabel] at found
  let x' := x.relabel j
  let y' := y.relabel j
  let rest' := rest.relabel j
  have ay := renameInto a j Δ keep
  have bx := renameInto b j Δ keep
  have cx := renameInto c j Δ keep
  have dy := renameInto d j Δ keep
  simp only [consGraphRename] at ay bx cx dy
  have one : D B Δ (consGraph single y' z) := found
  apply programCases consCode ![x',single] (goal.relabel j)
  intro γ k Θ front stay physical
  simp only [binaryInputsRename] at physical
  let p := x'.relabel k
  let q := y'.relabel k
  let t := rest'.relabel k
  let s := single.relabel k
  let yTail := (yt.relabel j).relabel k
  let xTail := (xt.relabel j).relabel k
  let l := (left.relabel j).relabel k
  let r := (right.relabel j).relabel k
  have firstTail := renameInto ay k Θ stay
  have secondTail := renameInto bx k Θ stay
  have first := renameInto cx k Θ stay
  have second := renameInto dy k Θ stay
  have singleY := renameInto one k Θ stay
  simp only [consGraphRename,zRelabel] at firstTail secondTail first second singleY
  have upper : D B Θ (appended front t l) :=
    consBackward front p s t yTail l physical (singletonAppend q s t yTail singleY firstTail) first
  have lower := singletonAppend q s xTail r singleY second
  have swapped := exact_LiteralConsShift p s t front xTail l r physical secondTail upper lower
  simpa only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel] using swapped

#print axioms exact_ScratchAdjacentConsSwap

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapProofV1
