module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsParserReverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinMalformedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (equalEqn headTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm cancelSuc sucNeZeroApply)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalSparseFieldInductionTargets (someCons malformed nonzero)
open NumberedWindowInternalSparseFieldExistentialProof (someConsCases)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparseFieldParserThinMalformedProof (rejectMalformed)
open NumberedWindowInternalOriginalRawConsParserReverseProof (exact_OriginalRawConsParserReverse)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesTargetsV2

attribute [local irreducible] programGraph

set_option maxHeartbeats 470000 in
theorem exact_SparseParsedCases : SparseParsedCases := by
  intro B α Γ raw decoded goal found atNil atCons
  let E := eqn raw z
  let C := someCons raw
  apply formulaCases E goal
  · let Δ := E :: Γ
    have e : D B Δ E := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have held := headTransport parser (suc decoded) raw z Fin.elim0 e (withHyp found E)
    obtain ⟨code⟩ := valueUnique parser (suc decoded) (suc z) ![z] held exact_OriginalSparseParserNil
    exact atNil Δ (fun _ mem => List.mem_cons_of_mem _ mem) e ⟨cancelSuc code⟩
  · apply formulaCases C goal
    · let Δ := C :: E.not :: Γ
      apply someConsCases raw goal (Γ := Δ) ⟨Derivation.hypothesis List.mem_cons_self⟩
      intro β j Θ head tail keep cell
      let q := raw.relabel j
      let d := decoded.relabel j
      have live := renameInto (withHyp (withHyp found E.not) C) j Θ keep
      simp only [parserRename,sucRelabel] at live
      have shape := consEquation q head tail cell
      have physical := headTransport parser (suc d) q (rawCons head tail) Fin.elim0 shape live
      apply exact_OriginalRawConsParserReverse head tail d (goal.relabel j) physical
      intro γ k Ξ scratch stay parsed entry smaller
      have e := renameInto shape k Ξ stay
      simp only [eqnRelabel,sucRelabel,typedPairRename] at e
      obtain ⟨equal⟩ := e
      obtain ⟨before⟩ := smaller
      have survives : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ξ := by
        intro f mem
        simpa only [formulaRelabelComposition] using stay _ (keep f
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
      have exactCell : D B Ξ (consGraph (d.relabel k) (head.relabel k) scratch) := by
        have tape : (![head.relabel k,scratch] : Fin 2 → OTerm γ) =
            Fin.cons (head.relabel k) (Fin.cons scratch Fin.elim0) := by
          funext i
          exact Fin.cases rfl (Fin.cases rfl (fun u => Fin.elim0 u)) i
        change D B Ξ (programGraph consCode (d.relabel k) ![head.relabel k,scratch]) at entry
        simpa only [tape,consGraph] using entry
      rw [formulaRelabelComposition]
      exact atCons γ (k ∘ j) Ξ (head.relabel k) (tail.relabel k) scratch survives
        (by simpa only [q,Term.relabel_relabel] using
          (show D B Ξ (eqn (q.relabel k) (rawCons (head.relabel k) (tail.relabel k))) from ⟨equal⟩))
        (by simpa only [q,Term.relabel_relabel] using
          (show D B Ξ (ID1Completion.InternalOriginalOrderSyntaxProof.ltF (tail.relabel k) (q.relabel k)) from
            ⟨orderRight (tail.relabel k) (symm equal) before⟩))
        parsed (by simpa only [d,Term.relabel_relabel] using exactCell)
    · let Δ := C.not :: E.not :: Γ
      have noCell : Derivation B Δ C.not := Derivation.hypothesis List.mem_cons_self
      have noNil : Derivation B Δ E.not :=
        Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)
      have malformedInput : D B Δ (malformed raw) := by
        simp only [malformed,nonzero,equalEqn]
        exact ⟨Derivation.conjunctionIntroduction noNil noCell⟩
      have no := rejectMalformed raw malformedInput
      obtain ⟨bad⟩ := valueUnique parser (suc decoded) z ![raw]
        (withHyp (withHyp found E.not) C.not) no
      exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

#print axioms exact_SparseParsedCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2
