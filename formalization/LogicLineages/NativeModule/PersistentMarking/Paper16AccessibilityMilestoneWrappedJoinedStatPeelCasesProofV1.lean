module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBoundedDescentNormalizerStepSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof

/-! Frozen target SHA-256 bb92b546cd0c80ce34dbc3819ee2d5b9fe4cd50a9d0d3dfa785386b1851cb847. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBoundedDescentNormalizerStepSupportProof (conjunctionReject)
open ID1Completion.InternalControlGraphSupportProof (programRename zeroSuccessorCases)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne byCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceProofV1 (exact_OpenStatPeelMatchedAdvance)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopProofV1 (exact_OpenStatPeelTerminalRead)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 760000 in
theorem exact_OpenStatPeelCases : OpenStatPeelCases := by
  intro B α Γ q r start stop fuel a b goal cells ran hd tl done advance
  apply zeroSuccessorCases Γ fuel goal
  · let h := eqn fuel z
    have terminal := exact_OpenStatPeelTerminalRead B α (h :: Γ) q r start stop fuel a b
      (addOne h cells) (addOne h ran) (addOne h hd) (addOne h tl)
      ⟨orLeft (Derivation.hypothesis List.mem_cons_self)⟩
    have proved := done α id (h :: Γ) (by
      intro f hf
      simpa only [renameIdentity] using List.mem_cons_of_mem h hf)
      (by simpa only [Term.relabel_id] using terminal.1)
      (by simpa only [Term.relabel_id] using terminal.2)
    simpa only [renameIdentity] using proved
  · intro β j Δ n keep fuelEq
    let q' := q.relabel j
    let r' := r.relabel j
    let start' := start.relabel j
    let stop' := stop.relabel j
    let fuel' := fuel.relabel j
    let a' := a.relabel j
    let b' := b.relabel j
    let test := programGraph statMatchingLambda (suc z) ![q',r']
    have cell := renameInto cells j Δ keep
    rw [consGraphRename] at cell
    have walked := renameInto ran j Δ keep
    rw [programRename,binaryInputsRename] at walked
    have first := renameInto hd j Δ keep
    have last := renameInto tl j Δ keep
    rw [exchangeImageUnaryRename] at first last
    apply byCases test (goal.relabel j)
    · have positive : D B (test :: Δ) test := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have successorRun : D B (test :: Δ) (programGraph statPeelIterate stop' ![suc n,start']) :=
        inputsTransport statPeelIterate stop' ![fuel',start'] ![suc n,start']
          (fun i => Fin.cases (addOne test fuelEq) (Fin.cases ⟨refl start'⟩ (fun e => Fin.elim0 e)) i)
          (addOne test walked)
      apply exact_OpenStatPeelMatchedAdvance B β (test :: Δ) q' r' start' n stop'
        (goal.relabel j) (addOne test cell) positive successorRun
      intro γ k Ω dom u v next retain left right nextCell _ tail
      let ren := k ∘ j
      have both (f : Formula α) (h : f ∈ Γ) : f.relabel ren ∈ Ω := by
        simpa only [ren,formulaRelabelComposition] using retain _ (List.mem_cons_of_mem _ (keep f h))
      have still := renameInto (addOne test fuelEq) k Ω retain
      rw [eqnRelabel,sucRelabel] at still
      have solved := advance γ ren Ω (n.relabel k) dom u v next both
        (by simpa only [ren,Term.relabel_relabel] using still)
        (by simpa only [q',ren,Term.relabel_relabel] using left)
        (by simpa only [r',ren,Term.relabel_relabel] using right) nextCell
        (by simpa only [stop',ren,Term.relabel_relabel] using tail)
      simpa only [ren,formulaRelabelComposition] using solved
    · let Ω := test.not :: Δ
      have no : D B Ω test.not := ⟨Derivation.hypothesis List.mem_cons_self⟩
      have zero : D B Ω (programGraph statMatchingLambda z ![q',r']) := by
        unfold test statMatchingLambda at no
        unfold statMatchingLambda
        exact conjunctionReject _ _ ![q',r'] no
      have terminal := exact_OpenStatPeelTerminalRead B β Ω q' r' start' stop' fuel' a' b'
        (addOne test.not cell) (addOne test.not walked) (addOne test.not first) (addOne test.not last)
        ⟨orRight zero.some⟩
      exact done β j Ω (fun f h => List.mem_cons_of_mem _ (keep f h)) terminal.1 terminal.2

#print axioms exact_OpenStatPeelCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesProofV1
