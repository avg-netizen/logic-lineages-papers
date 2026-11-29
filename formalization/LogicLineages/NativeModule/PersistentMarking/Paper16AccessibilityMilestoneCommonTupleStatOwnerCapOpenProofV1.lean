module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Frozen target 3060ca7742ea97daec64932ec37e558e274b6c899e10e5b677d49d12c536bd50. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsSupportProof (additionValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsProofV1 (exact_OpenScratchMemberBound)
open Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenTargetsV1

private theorem coverReport {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (C : Program 3) (s : Settings) (address raw cover : OTerm α)
    (least : D B Γ (unary rawLeast raw address))
    (covered : D B Γ (unary (scratchVertices C s) cover raw)) :
    D B Γ (unary (.composition (scratchVertices C s) (fun _ => rawLeast)) cover address) := by
  apply compositionValue (scratchVertices C s) (fun _ => rawLeast) cover ![address] ![raw] covered
  intro i
  obtain rfl := Fin.eq_zero i
  exact least

theorem exact_OpenStatOwnerCapReport : OpenStatOwnerCapReport := by
  intro C s B α Γ ya xa yr xr yc xc yl xl yv xv
  let cover : Program 1 := .composition (scratchVertices C s) (fun _ => rawLeast)
  let tape : Fin 2 → OTerm α := ![ya,xa]
  have y : D B Γ (programGraph (.composition cover (fun _ => .projection 0)) yc tape) := by
    apply compositionValue cover (fun _ => .projection 0) yc tape ![ya]
      (coverReport C s ya yr yc yl yv)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 tape
  have x : D B Γ (programGraph (.composition cover (fun _ => .projection 1)) xc tape) := by
    apply compositionValue cover (fun _ => .projection 1) xc tape ![xa]
      (coverReport C s xa xr xc xl xv)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 tape
  apply compositionValue addition
    (![.composition cover (fun _ => .projection 0),.composition cover (fun _ => .projection 1)] : Fin 2 → Program 2)
    (add yc xc) tape ![yc,xc] (additionValue yc xc)
  intro i
  exact Fin.cases y (Fin.cases x (fun noIndex => Fin.elim0 noIndex)) i

theorem exact_OpenStatCoveredOwnerBound : OpenStatCoveredOwnerBound := by
  intro B α Γ yc xc key present
  have onLeft : D B (memberGraph yc key :: Γ) (ltF key (add yc xc)) :=
    strictWeakTrans key yc (add yc xc)
      (exact_OpenScratchMemberBound B α _ yc key ⟨Derivation.hypothesis List.mem_cons_self⟩)
      (leftWeakAdd yc xc)
  have onRight : D B (memberGraph xc key :: Γ) (ltF key (add yc xc)) :=
    strictWeakTrans key xc (add yc xc)
      (exact_OpenScratchMemberBound B α _ xc key ⟨Derivation.hypothesis List.mem_cons_self⟩)
      (rightWeakAdd yc xc)
  obtain ⟨onLeft⟩ := onLeft
  obtain ⟨onRight⟩ := onRight
  obtain ⟨present⟩ := present
  exact ⟨disjunctionElimination present (Derivation.implicationIntroduction onLeft)
    (Derivation.implicationIntroduction onRight)⟩
#print axioms exact_OpenStatOwnerCapReport
#print axioms exact_OpenStatCoveredOwnerBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenProofV1
