module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (reconstructPair)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroRecover consForward)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (formulaCases withHyp)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListCodecDecompositionSupportProof (consTailDescent)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
  (exact_LexicalRequirementsNil exact_LexicalRequirementsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem impRename {β : Type} (p q : Formula α) (j : α → β) :
    (p.imp q).relabel j = (p.relabel j).imp (q.relabel j) := rfl

private theorem equivalenceIntro (L R : Formula α)
    (forward : D B (L :: Γ) L → D B (L :: Γ) R)
    (back : D B (R :: Γ) R → D B (R :: Γ) L) :
    D B Γ ((L.imp R) ⊓ (R.imp L)) := by
  have first := forward ⟨Derivation.hypothesis List.mem_cons_self⟩
  have second := back ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact andIntro (first.map Derivation.implicationIntroduction)
    (second.map Derivation.implicationIntroduction)

theorem exact_LexicalAppendAtReports (left right joined ctx : OTerm α)
    (law : D B Γ (lexicalAppendAt left))
    (actual : D B Γ (requirementAppend left right joined)) :
    D B Γ (requirementsHold left ctx ⊓ requirementsHold right ctx) ↔
      D B Γ (requirementsHold joined ctx) := by
  obtain ⟨all⟩ := exact_LexicalAppendAtUse left ![right,joined,ctx] law
  obtain ⟨run⟩ := actual
  have point := Derivation.implicationElimination all run
  exact ⟨fun h => h.map (Derivation.implicationElimination (Derivation.conjunctionLeft point)),
    fun h => h.map (Derivation.implicationElimination (Derivation.conjunctionRight point))⟩

private theorem nil (left right joined ctx : OTerm α)
    (zero : D B Γ (eqn left z)) : D B Γ (lexicalAppend left right joined ctx) := by
  let A := requirementAppend left right joined
  let L := requirementsHold left ctx ⊓ requirementsHold right ctx
  let R := requirementsHold joined ctx
  let Δ := A :: Γ
  have seen : D B Δ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have empty := withHyp zero A
  have happens := headTransport append joined left z ![right] empty seen
  have same := appendZeroRecover joined right happens
  have leftYes : D B Δ (requirementsHold left ctx) :=
    headTransport requirementCheck (suc z) z left ![ctx] (empty.map symm)
      (exact_LexicalRequirementsNil B α Δ ctx)
  apply Nonempty.map Derivation.implicationIntroduction
  apply equivalenceIntro L R
  · intro l
    exact headTransport requirementCheck (suc z) right joined ![ctx]
      ((withHyp same L).map symm) (andRight l)
  · intro r
    exact andIntro (withHyp leftYes R)
      (headTransport requirementCheck (suc z) joined right ![ctx] (withHyp same R) r)

set_option maxHeartbeats 550000 in
private theorem bothResults (left head tail right joined middle ctx idx ty : OTerm α)
    (first : D B Γ (consGraph left head tail)) (last : D B Γ (consGraph joined head middle))
    (pair : D B Γ (requirementEntry head idx ty))
    (law : D B Γ (lexicalAppendAt tail))
    (child : D B Γ (requirementAppend tail right middle)) :
    D B Γ (((requirementsHold left ctx ⊓ requirementsHold right ctx).imp (requirementsHold joined ctx)) ⊓
      ((requirementsHold joined ctx).imp (requirementsHold left ctx ⊓ requirementsHold right ctx))) := by
  let L := requirementsHold left ctx ⊓ requirementsHold right ctx
  let R := requirementsHold joined ctx
  apply equivalenceIntro L R
  · intro accepted
    have src := (exact_LexicalRequirementsCons B α (L :: Γ) head left tail idx ty ctx
      (withHyp first L) (withHyp pair L)).1 (andLeft accepted)
    have prior := (exact_LexicalAppendAtReports tail right middle ctx (withHyp law L) (withHyp child L)).1
      (andIntro (andRight src) (andRight accepted))
    exact (exact_LexicalRequirementsCons B α (L :: Γ) head joined middle idx ty ctx
      (withHyp last L) (withHyp pair L)).2 (andIntro (andLeft src) prior)
  · intro accepted
    have dest := (exact_LexicalRequirementsCons B α (R :: Γ) head joined middle idx ty ctx
      (withHyp last R) (withHyp pair R)).1 accepted
    have parts := (exact_LexicalAppendAtReports tail right middle ctx (withHyp law R) (withHyp child R)).2
      (andRight dest)
    have origin := (exact_LexicalRequirementsCons B α (R :: Γ) head left tail idx ty ctx
      (withHyp first R) (withHyp pair R)).2 (andIntro (andLeft dest) (andLeft parts))
    exact andIntro origin (andRight parts)

private def reads : Fin 2 → Program 1 := ![ID1Completion.InternalUnpair.left, ID1Completion.InternalUnpair.right]

private theorem decideHead (left head tail right joined middle ctx : OTerm α)
    (first : D B Γ (consGraph left head tail)) (last : D B Γ (consGraph joined head middle))
    (law : D B Γ (lexicalAppendAt tail))
    (child : D B Γ (requirementAppend tail right middle)) :
    D B Γ (((requirementsHold left ctx ⊓ requirementsHold right ctx).imp (requirementsHold joined ctx)) ⊓
      ((requirementsHold joined ctx).imp (requirementsHold left ctx ⊓ requirementsHold right ctx))) := by
  let P := (requirementsHold left ctx ⊓ requirementsHold right ctx)
  let Q := requirementsHold joined ctx
  apply queryCases reads ![head] ((P.imp Q) ⊓ (Q.imp P))
  intro β j fields Δ keep read
  simp only [inputsRename] at read
  have old := renameInto first j Δ keep
  have new := renameInto last j Δ keep
  have earlier := renameInto law j Δ keep
  have appendChild := renameInto child j Δ keep
  simp only [consGraphRename] at old new
  rw [lexicalAppendAtRename] at earlier
  simp only [requirementAppend,graph2Rename] at appendChild
  have pair : D B Δ (requirementEntry (head.relabel j) (fields 0) (fields 1)) :=
    reconstructPair (head.relabel j) (fields 0) (fields 1) (read 0) (read 1)
  have result := bothResults (left.relabel j) (head.relabel j) (tail.relabel j) (right.relabel j)
    (joined.relabel j) (middle.relabel j) (ctx.relabel j) (fields 0) (fields 1)
    old new pair earlier appendChild
  simpa only [P,Q,lexicalAppendRename,requirementsHold,
    ID1Completion.InternalRecursionGraphStepSyntaxProof.conjunctionRename,graph2Rename,
    impRename,
    ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,
    ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel] using result

private theorem nonempty (left head tail right joined ctx : OTerm α)
    (original : D B Γ (consGraph left head tail))
    (law : D B Γ (lexicalAppendAt tail)) : D B Γ (lexicalAppend left right joined ctx) := by
  let A := requirementAppend left right joined
  let L := requirementsHold left ctx ⊓ requirementsHold right ctx
  let R := requirementsHold joined ctx
  let Δ := A :: Γ
  let goal := (L.imp R) ⊓ (R.imp L)
  have run : D B Δ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  apply Nonempty.map Derivation.implicationIntroduction
  apply programCases append ![tail,right] goal
  intro β j Θ middle keep actual
  simp only [binaryInputsRename] at actual
  have before := renameInto (withHyp original A) j Θ keep
  have parent := renameInto run j Θ keep
  have prior := renameInto (withHyp law A) j Θ keep
  rw [consGraphRename] at before
  simp only [A,requirementAppend,graph2Rename] at parent
  rw [lexicalAppendAtRename] at prior
  have joinedCell := consForward (left.relabel j) (head.relabel j) (tail.relabel j) (right.relabel j)
    middle (joined.relabel j) before actual parent
  have result := decideHead (left.relabel j) (head.relabel j) (tail.relabel j) (right.relabel j)
    (joined.relabel j) middle (ctx.relabel j) before joinedCell prior actual
  simpa only [goal,L,R,requirementsHold,
    ID1Completion.InternalRecursionGraphStepSyntaxProof.conjunctionRename,graph2Rename,
    impRename,
    ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,
    ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel] using result

theorem exact_OpenLexicalAppend : OpenLexicalAppend := by
  apply exact_LexicalAppendInduction
  intro B α Γ left earlier
  apply exact_LexicalAppendAtIntro left
  intro β j Δ v keep
  let q := left.relabel j
  let goal := lexicalAppend q (v 0) (v 1) (v 2)
  let E := eqn q z
  have prior := renameInto earlier j Δ keep
  rw [lexicalAppendBelowRename] at prior
  apply formulaCases E goal
  · exact nil q (v 0) (v 1) (v 2) ⟨Derivation.hypothesis List.mem_cons_self⟩
  · apply exact_OpenScratchNonzeroCases B β (E.not :: Δ) q goal
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k Θ head tail stay cell
    have smaller := consTailDescent (q.relabel k) head tail cell
    have before := renameInto (withHyp prior E.not) k Θ stay
    rw [lexicalAppendBelowRename] at before
    have law := exact_LexicalAppendEarlier (q.relabel k) tail smaller before
    simp only [goal,lexicalAppendRename]
    exact nonempty (q.relabel k) head tail ((v 0).relabel k) ((v 1).relabel k) ((v 2).relabel k) cell law

#print axioms exact_LexicalAppendAtReports
#print axioms exact_OpenLexicalAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendProofV1
