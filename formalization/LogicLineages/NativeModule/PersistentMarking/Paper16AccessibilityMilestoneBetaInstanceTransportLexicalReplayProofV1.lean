module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport zeroSuccessorCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (reconstructPair)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalPairing (pairing)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayRowsProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

set_option maxHeartbeats 550000 in
private theorem older (raw entry tail index ty binder ctx selected : OTerm α)
    (cell : D B Γ (consGraph raw entry tail))
    (pair : D B Γ (requirementEntry entry (suc index) ty))
    (law : D B Γ (lexicalReplay tail binder ctx))
    (source : D B Γ (discharged tail binder (suc selected))) :
    D B Γ (lexicalReplay raw binder ctx) := by
  let goal := lexicalReplay raw binder ctx
  apply programCases pairing ![index,ty] goal
  intro β j Δ entry' keep newPair
  rw [binaryInputsRename] at newPair
  apply programCases consCode ![entry',selected.relabel j] (goal.relabel j)
  intro γ k Θ image stay newCell
  rw [binaryInputsRename] at newCell
  let n := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have initialCell := renameInto cell n Θ survives
  have initialPair := renameInto pair n Θ survives
  have known := renameInto law n Θ survives
  have checked := renameInto source n Θ survives
  simp only [consGraphRename] at initialCell
  simp only [requirementEntry,graph2Rename,sucRelabel] at initialPair
  simp only [discharged,graph2Rename,sucRelabel] at checked
  rw [lexicalReplayRename] at known
  have entryCell : D B Θ (requirementEntry (entry'.relabel k) (index.relabel n) (ty.relabel n)) := by
    have seen := renameInto newPair k Θ stay
    change D B Θ ((requirementEntry entry' (index.relabel j) (ty.relabel j)).relabel k) at seen
    simpa only [n,requirementEntry,graph2Rename,Term.relabel_relabel] using seen
  have listCell : D B Θ (consGraph image (entry'.relabel k) (selected.relabel n)) := by
    let left := entry'.relabel k
    let right := selected.relabel n
    change D B Θ (programGraph consCode image (Fin.cons left (Fin.cons right Fin.elim0)))
    have tape : (Fin.cons left (Fin.cons right Fin.elim0) : Fin 2 → OTerm γ) = ![left,right] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t)) i
    rw [tape]
    simpa only [left,right,n,Term.relabel_relabel] using newCell
  have done := exact_LexicalReplayOlder (raw.relabel n) (entry.relabel n) (tail.relabel n)
    (binder.relabel n) (index.relabel n) (ty.relabel n) (ctx.relabel n) (selected.relabel n)
    (entry'.relabel k) image initialCell initialPair known checked entryCell listCell
  simpa only [goal,n,formulaRelabelComposition,lexicalReplayRename,Term.relabel_relabel] using done

private theorem atIndex (raw entry tail index ty binder ctx selected : OTerm α)
    (cell : D B Γ (consGraph raw entry tail))
    (pair : D B Γ (requirementEntry entry index ty))
    (law : D B Γ (lexicalReplay tail binder ctx))
    (source : D B Γ (discharged tail binder (suc selected))) :
    D B Γ (lexicalReplay raw binder ctx) := by
  let goal := lexicalReplay raw binder ctx
  apply zeroSuccessorCases Γ index goal
  · let E := eqn index z
    let Δ := E :: Γ
    let Q := eqn ty binder
    have h₀ : D B Δ E := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have zeroPair : D B Δ (requirementEntry entry z ty) :=
      headTransport pairing entry index z ![ty] h₀ (withHyp pair E)
    apply formulaCases Q goal
    · exact exact_LexicalReplayNewest raw entry tail binder ty ctx selected
        (withHyp (withHyp cell E) Q) (withHyp zeroPair Q)
        (withHyp (withHyp law E) Q) (withHyp (withHyp source E) Q)
        ⟨Derivation.hypothesis List.mem_cons_self⟩
    · exact exact_LexicalReplayNewestReject raw entry tail binder ty ctx selected
        (withHyp (withHyp cell E) Q.not) (withHyp zeroPair Q.not)
        (withHyp (withHyp source E) Q.not) ⟨Derivation.hypothesis List.mem_cons_self⟩
  · intro β j Δ pred keep eq
    have cell' := renameInto cell j Δ keep
    have pair' := renameInto pair j Δ keep
    have law' := renameInto law j Δ keep
    have source' := renameInto source j Δ keep
    rw [consGraphRename] at cell'
    rw [lexicalReplayRename] at law'
    simp only [requirementEntry,graph2Rename] at pair'
    simp only [discharged,graph2Rename,sucRelabel] at source'
    let e := entry.relabel j
    have physical : D B Δ (requirementEntry e (suc pred) (ty.relabel j)) :=
      headTransport pairing e (index.relabel j) (suc pred) ![ty.relabel j] eq pair'
    simp only [goal,lexicalReplayRename]
    exact older (raw.relabel j) e (tail.relabel j) pred (ty.relabel j) (binder.relabel j)
      (ctx.relabel j) (selected.relabel j) cell' physical law' source'

private theorem replayCons (raw entry tail index ty binder ctx : OTerm α)
    (cell : D B Γ (consGraph raw entry tail))
    (pair : D B Γ (requirementEntry entry index ty))
    (law : D B Γ (lexicalReplay tail binder ctx)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  let goal := lexicalReplay raw binder ctx
  apply optionGraphCases requirementDischarge ![tail,binder] goal
  · intro β j Δ keep failed
    have cell' := renameInto cell j Δ keep
    have pair' := renameInto pair j Δ keep
    have law' := renameInto law j Δ keep
    rw [consGraphRename] at cell'
    rw [lexicalReplayRename] at law'
    simp only [requirementEntry,graph2Rename] at pair'
    simp only [binaryInputsRename] at failed
    simp only [goal,lexicalReplayRename]
    exact exact_LexicalReplayZeroTail (raw.relabel j) (entry.relabel j) (tail.relabel j)
      (binder.relabel j) (index.relabel j) (ty.relabel j) (ctx.relabel j) cell' pair' law' failed
  · intro β j Δ selected keep report
    have cell' := renameInto cell j Δ keep
    have pair' := renameInto pair j Δ keep
    have law' := renameInto law j Δ keep
    rw [consGraphRename] at cell'
    rw [lexicalReplayRename] at law'
    simp only [requirementEntry,graph2Rename] at pair'
    simp only [binaryInputsRename] at report
    simp only [goal,lexicalReplayRename]
    exact atIndex (raw.relabel j) (entry.relabel j) (tail.relabel j) (index.relabel j)
      (ty.relabel j) (binder.relabel j) (ctx.relabel j) selected cell' pair' law' report

private def pairQueries : Fin 2 → Program 1 := ![ID1Completion.InternalUnpair.left,ID1Completion.InternalUnpair.right]

private theorem openPair (raw entry tail binder ctx : OTerm α)
    (cell : D B Γ (consGraph raw entry tail)) (law : D B Γ (lexicalReplay tail binder ctx)) :
    D B Γ (lexicalReplay raw binder ctx) := by
  let goal := lexicalReplay raw binder ctx
  apply queryCases pairQueries ![entry] goal
  intro β j fields Δ keep reports
  rw [inputsRename] at reports
  have cell' := renameInto cell j Δ keep
  have law' := renameInto law j Δ keep
  rw [consGraphRename] at cell'
  rw [lexicalReplayRename] at law'
  have cellPair : D B Δ (requirementEntry (entry.relabel j) (fields 0) (fields 1)) :=
    reconstructPair (entry.relabel j) (fields 0) (fields 1) (reports 0) (reports 1)
  simp only [goal,lexicalReplayRename]
  exact replayCons (raw.relabel j) (entry.relabel j) (tail.relabel j)
    (fields 0) (fields 1) (binder.relabel j) (ctx.relabel j) cell' cellPair law'

theorem exact_OpenLexicalReplay : OpenLexicalReplay := by
  apply exact_LexicalReplayInduction
  intro B α Γ raw earlier
  apply exact_LexicalReplayAtIntro raw
  intro β j Δ v keep
  let q := raw.relabel j
  let bind := v 0
  let ctx := v 1
  let goal := lexicalReplay q bind ctx
  let E := eqn q z
  have prior := renameInto earlier j Δ keep
  rw [lexicalReplayBelowRename] at prior
  apply formulaCases E goal
  · exact exact_LexicalReplayNil q bind ctx ⟨Derivation.hypothesis List.mem_cons_self⟩
  · apply exact_OpenScratchNonzeroCases B β (E.not :: Δ) q goal ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k Θ entry tail stay cell
    have earlier' := renameInto (withHyp prior E.not) k Θ stay
    rw [lexicalReplayBelowRename] at earlier'
    have smaller := consTailDescent (q.relabel k) entry tail cell
    have law := exact_LexicalReplayEarlier (q.relabel k) tail smaller earlier'
    have here := exact_LexicalReplayAtUse tail ![bind.relabel k,ctx.relabel k] law
    simp only [goal,lexicalReplayRename]
    exact openPair (q.relabel k) entry tail (bind.relabel k) (ctx.relabel k) cell here

#print axioms exact_OpenLexicalReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayProofV1
