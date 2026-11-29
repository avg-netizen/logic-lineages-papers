module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! The image bags retain the literal original comparator, including collisions.
Frozen target SHA-256 `2a38ffb7074a4631798aa71755d1ca185297cd3b54ecca0577f72629c56830f0`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagProofV2 (exact_RawMatrixBagTransport)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesProofV1 (exact_OpenRawExchangeBagCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsOpenProofV1 (exact_RawExchangeBagReports)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagImageTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenExchangeBagImage : OpenExchangeBagImage := by
  intro bound B α Γ input depth left right afterLeft afterRight held f g
  let goal := programGraph rawExchangeBag (suc z) ![afterLeft,afterRight]
  apply exact_OpenRawExchangeBagCases B α Γ left right goal held
  intro β j Δ fScratch gScratch keep pf pg same
  obtain ⟨pf⟩ := pf
  obtain ⟨pg⟩ := pg
  have readF := renameInto f j Δ keep
  have readG := renameInto g j Δ keep
  simp only [programRename,tripleInputsRename] at readF readG
  obtain ⟨readF⟩ := readF
  obtain ⟨readG⟩ := readG
  apply exact_RawMatrixBagTransport bound B β Δ (input.relabel j) (depth.relabel j)
    (left.relabel j) (right.relabel j) fScratch gScratch (afterLeft.relabel j) (afterRight.relabel j)
    (goal.relabel j) ⟨.conjunctionIntroduction pf readF⟩ ⟨.conjunctionIntroduction pg readG⟩ same
  intro γ k Ω fImage gImage stay pfImage pgImage imageCounts
  simp only [goal,programRename,binaryInputsRename,sucRelabel,zRelabel]
  exact (exact_RawExchangeBagReports B γ Ω ((afterLeft.relabel j).relabel k) ((afterRight.relabel j).relabel k)
    fImage gImage pfImage pgImage).mpr imageCounts

#print axioms exact_OpenExchangeBagImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1
