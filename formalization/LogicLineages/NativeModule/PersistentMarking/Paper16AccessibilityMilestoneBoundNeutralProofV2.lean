module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicShapeDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Proof of the frozen `BoundNeutral`
(`Paper16AccessibilityMilestoneBoundNeutralTargetsV2`; Fable D, 28 November 2026): the text of
`NumberedWindowInternalLiteralNeutralAtomProof.exact_OpenLiteralVariableNeutral` at tag 1 — the
shape decode of the recognizer, the literal head report, and `1 < 2` for the equality test. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open SourceComputabilityFormulaSupportProof (numeral)
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalEqualityTestProof (rejectForwardOrder)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalAtomicRefinement (atomSource)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralNeutralAtomProof
  (neutralSource zeroBelowSuccessor literalHead neutralFromHeader)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2

attribute [local irreducible] programGraph

theorem exact_BoundNeutral : BoundNeutral := by
  intro body α Γ x known
  have known' : Nonempty (Derivation body Γ (programGraph (atomSource 1 (1 + 1)) (suc z) ![x])) :=
    known
  apply exact_OpenLiteralAtomicShapeDecode 1 1 x (atom neutralSource x) known'
  intro β j Δ c t tail _ length shape
  rcases tail with _ | ⟨n, _ | ⟨d, tail⟩⟩ <;> simp at length
  rw [atomRename]
  obtain ⟨shell, head⟩ := literalHead (B := body) (Γ := Δ) 1 c t [t, n]
  have small : Nonempty (Derivation body Δ (ltF (numeral 1 : OTerm β) (numeral 2))) :=
    successorOrder (numeral 0) (numeral 1) (zeroBelowSuccessor (z : OTerm β))
  have neutral := neutralFromHeader _ (numeral 1) shell head
    (rejectForwardOrder (numeral 1) (numeral 2) small)
  obtain ⟨e⟩ := shape
  exact headTransport neutralSource (suc z) _ (x.relabel j) ![] ⟨symm e⟩ neutral

#print axioms exact_BoundNeutral

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralProofV2
