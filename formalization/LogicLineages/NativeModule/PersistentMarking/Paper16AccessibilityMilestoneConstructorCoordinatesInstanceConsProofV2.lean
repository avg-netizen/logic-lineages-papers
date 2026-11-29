module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFilterInclusionSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRetainedScanEqualityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFilterInclusionMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z zRelabel suc sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFilterInclusionMemberConsProof (consInversion)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRetainedScanEqualityProof (equalityOfHit)
open NumberedWindowInternalSparseFilterInclusionSyntaxProof (missGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2 (exact_SparseParsedCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_MatrixConsImageCases : MatrixConsImageCases := by
  intro bound B α Γ input depth head tail output goal held consume
  apply exact_MatrixTermReportCases bound B α Γ input depth head goal
  intro β j Δ row first retain _ _ term
  let I := input.relabel j
  let Dp := depth.relabel j
  let h := head.relabel j
  let t := tail.relabel j
  let w := output.relabel j
  have original := renameInto held j Δ retain
  simp only [programRename,tripleInputsRename,rawConsRename] at original
  apply programCases (matrixArgumentValue bound) ![I,Dp,t] (goal.relabel j)
  intro γ k Θ rest keep tailReport
  rw [tripleInputsRename] at tailReport
  have term' := renameInto term k Θ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at term'
  have g := renameInto original k Θ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at g
  have assembled := exact_MatrixProjectedCons bound B γ Θ (I.relabel k) (Dp.relabel k)
    (h.relabel k) (t.relabel k) (first.relabel k) rest term' tailReport
  have shape := valueUnique (matrixArgumentValue bound) (w.relabel k) (rawCons (first.relabel k) rest)
    ![I.relabel k,Dp.relabel k,rawCons (h.relabel k) (t.relabel k)] g assembled
  rw [formulaRelabelComposition j k goal]
  exact consume γ (k ∘ j) Θ (first.relabel k) rest (keepThrough j k retain keep)
    (by simpa only [I,Dp,h,Term.relabel_relabel] using term')
    (by simpa only [I,Dp,t,Term.relabel_relabel] using tailReport)
    (by simpa only [w,Term.relabel_relabel] using shape)

private theorem sameFields (h t a b : OTerm α)
    (same : D B Γ (eqn (rawCons h t) (rawCons a b))) :
    D B Γ (eqn h a) ∧ D B Γ (eqn t b) := by
  have first := canonicalCell (body := B) (Γ := Γ) h t
  have other := canonicalCell (body := B) (Γ := Γ) a b
  have ah := moveUnary cellHead h (rawCons h t) (rawCons a b) same (andL (andR first))
  have bt := moveUnary cellTail t (rawCons h t) (rawCons a b) same (andR (andR first))
  exact ⟨valueUnique cellHead h a ![rawCons a b] ah (andL (andR other)),
    valueUnique cellTail t b ![rawCons a b] bt (andR (andR other))⟩

theorem exact_ParsedConsMemberCases : ParsedConsMemberCases := by
  intro B α Γ first rest out scratch key goal form parsed member atHead atTail
  apply exact_SparseParsedCases B α Γ out scratch goal parsed
  · intro Δ retain eq _
    obtain ⟨known⟩ := form
    obtain ⟨empty⟩ := eq
    have bad := trans (symm (Derivation.weakening retain known)) empty
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ h t ts keep coded _ tail cell
    let f := first.relabel j
    let r := rest.relabel j
    let a := key.relabel j
    have orig := renameInto form j Δ keep
    simp only [eqnRelabel,rawConsRename] at orig
    obtain ⟨lf⟩ := orig
    obtain ⟨right⟩ := coded
    have align := sameFields f r h t ⟨trans (symm lf) right⟩
    have inside := renameInto member j Δ keep
    rw [graphRename] at inside
    have split := consInversion (scratch.relabel j) h ts a cell inside
    apply stationaryCases split
    · let H := (missGraph h a).not
      have belonging (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ H :: Δ :=
        List.mem_cons_of_mem _ (keep p hp)
      have equal := equalityOfHit h a (hyp (body := B) (Γ := Δ))
      obtain ⟨q⟩ := wk (g := H) align.1
      obtain ⟨hit⟩ := equal
      exact atHead β j (H :: Δ) belonging ⟨trans q hit⟩
    · let H := memberGraph ts a
      have belonging (p : Formula α) (hp : p ∈ Γ) : p.relabel j ∈ H :: Δ :=
        List.mem_cons_of_mem _ (keep p hp)
      obtain ⟨q⟩ := wk (g := H) align.2
      have source : D B (H :: Δ) (parserGraph (suc ts) r) :=
        moveUnary parser (suc ts) t r ⟨symm q⟩ (wk tail)
      exact atTail β j (H :: Δ) ts belonging source hyp

#print axioms exact_MatrixConsImageCases
#print axioms exact_ParsedConsMemberCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInstanceConsProofV2
