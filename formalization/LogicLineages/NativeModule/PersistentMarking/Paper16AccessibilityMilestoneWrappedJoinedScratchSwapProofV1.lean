module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsShiftProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof

/-! Frozen targets SHA-256 `989552c99786785050f8def7257da0c20c9e0fcdba19719b6d91ae2b76b3ff93`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroValue consBackward)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof (binaryCases)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountConsShiftProof (exact_LiteralConsShift)
open Paper16AccessibilityMilestoneWrappedJoinedScratchSwapTargetsV1

attribute [local irreducible] programGraph

theorem exact_ScratchPermutationFromAdjacentCons : ScratchPermutationFromAdjacentCons := by
  intro B α Γ a b tail ta tb ab ba aTail bTail left right
  change Nonempty (Derivation B Γ (graph2 permutation (suc z) ab ba))
  apply binaryCases consCode b z _
  intro β j Δ bOne keep single
  simp only [graph2Rename,sucRelabel,zRelabel] at single ⊢
  have aTail' := renameInto aTail j Δ keep
  have bTail' := renameInto bTail j Δ keep
  have left' := renameInto left j Δ keep
  have right' := renameInto right j Δ keep
  simp only [consGraphRename] at aTail' bTail' left' right'
  apply binaryCases consCode (a.relabel j) bOne _
  intro γ k Θ preamble stay both
  simp only [graph2Rename,sucRelabel,zRelabel]
  have bOne' := renameInto single k Θ stay
  simp only [graph2Rename,zRelabel] at bOne'
  have aTail'' := renameInto aTail' k Θ stay
  have bTail'' := renameInto bTail' k Θ stay
  have left'' := renameInto left' k Θ stay
  have right'' := renameInto right' k Θ stay
  simp only [consGraphRename] at aTail'' bTail'' left'' right''
  let x := (a.relabel j).relabel k
  let y := (b.relabel j).relabel k
  let rest := (tail.relabel j).relabel k
  let onlyB := bOne.relabel k
  let baseA := (ta.relabel j).relabel k
  let baseB := (tb.relabel j).relabel k
  let lhs := (ab.relabel j).relabel k
  let rhs := (ba.relabel j).relabel k
  have onB := consBackward onlyB y z rest rest baseB bOne' (appendZeroValue rest) bTail''
  have first := consBackward preamble x onlyB rest baseB lhs both onB left''
  have last := consBackward onlyB y z baseA baseA rhs bOne' (appendZeroValue baseA) right''
  exact exact_LiteralConsShift x onlyB rest preamble baseA lhs rhs both aTail'' first last

#print axioms exact_ScratchPermutationFromAdjacentCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedScratchSwapProofV1
