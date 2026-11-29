module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationFixedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

/-! Frozen target SHA-256 f4df33bd4ba68ba49d3d81f860b633cc862690a06bdcce8902a7533d941f8846. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeReject)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue recursionZeroValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consDestruction)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTickIterationFixedProof (exact_OpenTickIterationFixed)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop tickStep)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTapeProof (zeroNotOne)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem iterateEq : statPeelIterate = tickLoop statPeelStateStep := by
  have select : (![.projection 1] : Fin 1 → Program 3) = (fun _ => .projection 1) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [statPeelIterate,tickLoop,tickStep,select]

private theorem atZero (start fuel : OTerm α)
    (zero : D B Γ (eqn fuel z)) :
    D B Γ (programGraph statPeelIterate start ![fuel,start]) := by
  have result : D B Γ (programGraph statPeelIterate start ![z,start]) := by
    rw [iterateEq]
    exact recursionZeroValue (.projection 0) (tickStep statPeelStateStep) start ![start]
      (projectionValue 0 ![start])
  apply inputsTransport statPeelIterate start ![z,start] ![fuel,start] _ result
  exact fun i => Fin.cases (zero.map symm) (Fin.cases ⟨refl start⟩ (fun k => Fin.elim0 k)) i

private theorem atFixed (q r start fuel : OTerm α) (cells : D B Γ (consGraph start q r))
    (zero : D B Γ (programGraph statMatchingLambda z ![q,r])) :
    D B Γ (programGraph statPeelIterate start ![fuel,start]) := by
  let test := onStatPair statMatchingLambda
  let xs : Fin 1 → OTerm α := ![start]
  have reads := consDestruction start q r cells
  have bad : D B Γ (programGraph test z xs) := by
    apply compositionValue statMatchingLambda ![headCode,tailCode] z xs ![q,r] zero
    exact fun i => Fin.cases (andL reads) (Fin.cases (andL (andR reads)) (fun j => Fin.elim0 j)) i
  have fixed : D B Γ (programGraph statPeelStateStep start xs) :=
    zeroBranchIntro (normalize test) (.projection 0) (onStatPair statPeeledChildren) start xs
      (normalizeReject test xs (zeroNotOne test xs bad)) (projectionValue 0 xs)
  rw [iterateEq]
  exact exact_OpenTickIterationFixed statPeelStateStep start fuel fixed

set_option maxHeartbeats 420000 in
theorem exact_OpenStatPeelTerminalRead : OpenStatPeelTerminalRead := by
  intro B α Γ q r start stop fuel a b cells walked ha hb branch
  let p := eqn fuel z
  let t := programGraph statMatchingLambda z ![q,r]
  obtain ⟨chs⟩ := branch
  obtain ⟨cons⟩ := cells
  have zero : Derivation B Γ (p.imp (programGraph statPeelIterate start ![fuel,start])) := by
    apply Derivation.implicationIntroduction
    exact (atZero start fuel ⟨Derivation.hypothesis List.mem_cons_self⟩).some
  have fixed : Derivation B Γ (t.imp (programGraph statPeelIterate start ![fuel,start])) := by
    apply Derivation.implicationIntroduction
    exact (atFixed q r start fuel ⟨addHyp cons t⟩ ⟨Derivation.hypothesis List.mem_cons_self⟩).some
  have same : D B Γ (eqn start stop) :=
    valueUnique statPeelIterate start stop ![fuel,start] ⟨disjunctionElimination chs zero fixed⟩ walked
  have views := consDestruction start q r ⟨cons⟩
  exact ⟨valueUnique headCode q a ![stop] (exchangeImageUnaryTape headCode start stop q same (andL views)) ha,
    valueUnique tailCode r b ![stop] (exchangeImageUnaryTape tailCode start stop r same (andL (andR views))) hb⟩

#print axioms exact_OpenStatPeelTerminalRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1
