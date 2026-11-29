module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (joinRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1 (exact_OpenLexicalJoinPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 570000 in
theorem exact_OpenLexicalPhysicalJoin : OpenLexicalPhysicalJoin := by
  intro n L R B α Γ tape need goal holds use
  apply programCases L tape goal
  intro β j Δ left keep readL
  let one := fun i => (tape i).relabel j
  apply programCases R one (goal.relabel j)
  intro γ k Ξ right keep' readR
  let m := k ∘ j
  let xs := fun i => (tape i).relabel m
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  have joined := renameInto holds m Ξ retain
  have oldL := renameInto readL k Ξ keep'
  simp only [programRename,Term.relabel_relabel] at oldL
  simp only [one,Term.relabel_relabel] at readR
  simp only [programRename,sucRelabel] at joined
  have openJoin := binaryRecover joinRequirements L R (suc (need.relabel m)) (left.relabel k)
    right xs joined oldL readR
  rw [formulaRelabelComposition]
  apply exact_OpenLexicalJoinPositive B γ Ξ (left.relabel k) right (need.relabel m) (goal.relabel m) openJoin
  intro δ h Ω a b held ea eb result
  let p := h ∘ m
  let ys := fun i => (tape i).relabel p
  have retain' : ∀ f ∈ Γ, f.relabel p ∈ Ω := by
    intro f mem
    exact (formulaRelabelComposition m h f) ▸ held (f.relabel m) (retain f mem)
  have aRead := renameInto oldL h Ω held
  have bRead := renameInto readR h Ω held
  simp only [programRename,Term.relabel_relabel] at aRead bRead
  simp only [Term.relabel_relabel] at ea
  have eA := outputTransport L (left.relabel (h ∘ k)) (suc a) ys ea aRead
  have eB := outputTransport R (right.relabel h) (suc b) ys eb bRead
  rw [formulaRelabelComposition]
  exact use δ p Ω a b retain' eA eB (by simpa only [p,Term.relabel_relabel] using result)

#print axioms exact_OpenLexicalPhysicalJoin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalJoinProofV1
