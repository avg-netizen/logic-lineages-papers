module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Proof of the frozen `CarrierShapeCasesOnJoinedWindow`
(`Paper16AccessibilityMilestoneCarrierShapeTargetsV2`; Fable D, 28 November 2026).

Open the carrier (`carrierWindowCases`); the covered half of its joined window report gives the
installed syntax hit at the least representative (`exact_OpenCoveredMemoObservations`); the
installed syntax over a headered leaf lists a header (`exact_UnitAuxSyntaxHeaders`); each header
binds its ordered fields and the packing equation (`exact_OpenCoverHeaderFields`). -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.SourcePresentation ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt headersAt layout)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (carrierWindowCases joinedWindowHalves)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders headersCases)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2

attribute [local irreducible] programGraph

theorem exact_CarrierShapeCasesOnJoinedWindow : CarrierShapeCasesOnJoinedWindow := by
  intro S K W A s base Tg V baseM scalarEq leafLaw c α Γ q goal held use
  let B := sourceBody A.presentation c
  let tv := A.typeGuard
  let Q := joinedAuxiliaryWindow s base Tg V tv baseM
  apply carrierWindowCases A c Q scalarEq q goal held
  intro β j Δ ctx ty k keep report window least
  obtain ⟨_, _, covered⟩ := joinedWindowHalves s base Tg V tv baseM ctx ty k window
  obtain ⟨seen⟩ := exact_OpenCoveredMemoObservations (measuredStrictCover V tv baseM) s base Tg
    (unitAuxSyntax V tv) ctx ty k covered
  have seen' : Derivation B Δ (coverageReport (measuredStrictCover V tv baseM) s ctx k ⊓
      unary (unitAuxSyntax V tv) (suc z) k) := seen
  have syn : Nonempty (Derivation B Δ (unary (unitAuxSyntax V tv) (suc z) k)) :=
    ⟨Derivation.conjunctionRight seen'⟩
  have headers := exact_UnitAuxSyntaxHeaders V tv leafLaw B β Δ k syn
  apply headersCases layout k (goal.relabel j) headers
  intro tag arity listed
  let H : Formula β := headerAt tag arity k
  apply exact_OpenCoverHeaderFields tag arity B β (H :: Δ) k (goal.relabel j)
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro γ m Ω fields retain len reports same
  let n := m ∘ j
  have all (f : Formula α) (mem : f ∈ Γ) : f.relabel n ∈ Ω := by
    simpa only [n, formulaRelabelComposition] using
      retain _ (List.mem_cons_of_mem _ (keep f mem))
  have lifted (φ : Formula β) (h : Nonempty (Derivation B Δ φ)) :
      Nonempty (Derivation B Ω (φ.relabel m)) := renameInto (addOne H h) m Ω retain
  have report' := lifted _ report
  have window' := lifted _ window
  have least' := lifted _ least
  have header' : Nonempty (Derivation B Ω (H.relabel m)) :=
    renameInto ⟨Derivation.hypothesis List.mem_cons_self⟩ m Ω retain
  rw [addressReportRename, Term.relabel_relabel] at report'
  rw [windowRename] at window'
  simp only [programRename, tripleInputsRename, sucRelabel] at least'
  simp only [H, headerAt, unaryRename, sucRelabel, zRelabel] at header'
  have result := use tag arity listed γ n Ω (ctx.relabel m) (ty.relabel m) (k.relabel m) fields
    all report' window' least' header' len reports same
  simpa only [n, formulaRelabelComposition] using result

#print axioms exact_CarrierShapeCasesOnJoinedWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeProofV2
