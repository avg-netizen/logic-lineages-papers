module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 leftOf rightOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryRecover reconstructPair)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalLiteralScratchErase (state)
open NumberedWindowInternalLiteralScratchEraseFoundProof (found)
open NumberedWindowInternalLiteralScratchEraseReinsertProof (reinsert)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesProofV1 (scratchEraseHitRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberTargetsV1

attribute [local irreducible] programGraph

private def queries : Fin 3 → Program 2 := ![state,leftOf state,rightOf state]

private theorem recoveredHit {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (raw needle : OTerm α) (ys : Fin 3 → OTerm α)
    (reports : ∀ i, D B Γ (programGraph (queries i) (ys i) ![raw,needle]))
    (member : D B Γ (memberGraph raw needle)) :
    D B Γ (scratchEraseHit raw needle (ys 0) (ys 2)) := by
  let p := ID1Completion.InternalPairing.pairing
  have selected : D B Γ (graph2 state (ys 0) raw needle) := reports 0
  have bit := unaryRecover ID1Completion.InternalUnpair.left state (ys 1) (ys 0)
    ![raw,needle] (reports 1) (reports 0)
  have rest := unaryRecover ID1Completion.InternalUnpair.right state (ys 2) (ys 0)
    ![raw,needle] (reports 2) (reports 0)
  have paired := reconstructPair (ys 0) (ys 1) (ys 2) bit rest
  have success := found raw needle (ys 0) (ys 1) (ys 2) selected paired member
  exact andIntro selected (headTransport p (ys 0) (ys 1) (suc z) ![ys 2] success paired)

theorem exact_ScratchEraseMemberCases : ScratchEraseMemberCases := by
  intro B α Γ raw needle goal member next
  apply queryCases queries ![raw,needle] goal
  intro β j Δv Δ keep reports
  rw [binaryInputsRename] at reports
  have seen := renameInto member j Δ keep
  rw [graphRename] at seen
  have hit := recoveredHit (raw.relabel j) (needle.relabel j) Δv reports seen
  apply programCases consCode ![needle.relabel j,Δv 2] (goal.relabel j)
  intro γ k Θ rebuilt stay cell
  rw [binaryInputsRename] at cell
  have report := renameInto hit k Θ stay
  rw [scratchEraseHitRename] at report
  let raw' := (raw.relabel j).relabel k
  let needle' := (needle.relabel j).relabel k
  let code := (Δv 0).relabel k
  let rest := (Δv 2).relabel k
  have actualCell : D B Θ (consGraph rebuilt needle' rest) := by
    change D B Θ (programGraph consCode rebuilt (Fin.cons needle' (Fin.cons rest Fin.elim0)))
    have tape : (Fin.cons needle' (Fin.cons rest Fin.elim0) : Fin 2 → OTerm γ) = ![needle',rest] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t)) i
    rw [tape]
    exact cell
  have compare := reinsert raw' needle' code (suc z) rest rebuilt
    (report.map Derivation.conjunctionLeft) (report.map Derivation.conjunctionRight)
    ⟨refl _⟩ actualCell
  have survives : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Θ := by
    intro f mem
    simpa only [formulaRelabelComposition] using stay (f.relabel j) (keep f mem)
  rw [formulaRelabelComposition]
  exact next γ (k ∘ j) Θ code rest rebuilt survives
    (by simpa only [raw',needle',Term.relabel_relabel] using report)
    (by simpa only [needle',Term.relabel_relabel] using actualCell)
    (by simpa only [raw',Term.relabel_relabel] using compare)

#print axioms exact_ScratchEraseMemberCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberProofV1
